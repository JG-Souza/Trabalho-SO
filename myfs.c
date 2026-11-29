#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include "myfs.h"
#include "vfs.h"
#include "inode.h"
#include "util.h"

// Infraestrutura: superbloco (formato persistente, versao 1).
// Setor 0 reservado, setor 1 superbloco, setor 2 em diante i-nodes.
// Depois dos i-nodes: bitmap de blocos de dados e blocos de dados.
#define MYFS_SUPERBLOCK_SECTOR 1u
#define MYFS_MAGIC 0x4D594653u
#define MYFS_VERSION 1u
#define MYFS_ROOT_INODE 1u
#define MYFS_BLOCKS_PER_BITMAP_SECTOR (DISK_SECTORDATASIZE * 8u)

typedef struct {
    unsigned int magic;
    unsigned int version;
    unsigned int blockSize;       // Bytes por bloco
    unsigned int inodeSectors;    // Quantidade de setores de i-nodes
    unsigned int bitmapStart;     // LBA inicial do bitmap de blocos
    unsigned int bitmapSectors;   // Quantidade de setores do bitmap
    unsigned int dataStart;       // LBA inicial da area de dados
    unsigned int dataBlocks;      // Quantidade de blocos na area de dados
    unsigned int rootInode;       // Numero do i-node do diretorio raiz
} MyFSSuperblock;

#define MYFS_SB_FIELDS 9u

// A VFS do simulador admite um unico sistema de arquivos raiz montado.
typedef struct {
    Disk *disk;
    MyFSSuperblock superblock;
} MyFSMount;

static MyFSMount mountedFS;

// Valida o layout antes de gravar ou aceitar metadados vindos do disco.
static int superblockValid(Disk *d, const MyFSSuperblock *sb) {
    if (!d || !sb || sb->magic != MYFS_MAGIC ||
        sb->version != MYFS_VERSION || sb->rootInode != MYFS_ROOT_INODE ||
        sb->blockSize == 0 || sb->blockSize % DISK_SECTORDATASIZE != 0 ||
        sb->inodeSectors == 0 || sb->bitmapSectors == 0 ||
        sb->dataBlocks == 0 || sb->dataBlocks > INT_MAX)
        return 0;

    unsigned long long inodeEnd = (unsigned long long)inodeAreaBeginSector()
                                  + sb->inodeSectors;
    unsigned long long bitmapEnd = inodeEnd + sb->bitmapSectors;
    unsigned long long dataEnd = bitmapEnd + (unsigned long long)sb->dataBlocks
                                 * (sb->blockSize / DISK_SECTORDATASIZE);
    return inodeEnd == sb->bitmapStart && bitmapEnd == sb->dataStart &&
           (unsigned long long)sb->bitmapSectors * MYFS_BLOCKS_PER_BITMAP_SECTOR
               >= sb->dataBlocks &&
           (unsigned long long)sb->inodeSectors * inodeNumInodesPerSector()
               <= UINT_MAX &&
           dataEnd <= diskGetNumSectors(d) && dataEnd - 1 <= UINT_MAX;
}

// Serializa os campos, sem depender do alinhamento de structs em memoria.
// Retorna 0 em caso de sucesso e -1 em caso de erro.
static int superblockSave(Disk *d, const MyFSSuperblock *sb) {
    if (!superblockValid(d, sb)) return -1;
    unsigned char sector[DISK_SECTORDATASIZE] = {0};
    unsigned int fields[MYFS_SB_FIELDS] = {
        sb->magic, sb->version, sb->blockSize, sb->inodeSectors,
        sb->bitmapStart, sb->bitmapSectors, sb->dataStart,
        sb->dataBlocks, sb->rootInode
    };
    for (unsigned int i = 0; i < MYFS_SB_FIELDS; i++)
        ul2char(fields[i], sector + i * sizeof(unsigned int));
    return diskWriteSector(d, MYFS_SUPERBLOCK_SECTOR, sector);
}

// Le e valida o superbloco; nao altera a saida se houver erro.
static int superblockLoad(Disk *d, MyFSSuperblock *sb) {
    unsigned char sector[DISK_SECTORDATASIZE];
    unsigned int fields[MYFS_SB_FIELDS] = {0};
    if (!d || !sb || diskReadSector(d, MYFS_SUPERBLOCK_SECTOR, sector) != 0)
        return -1;
    for (unsigned int i = 0; i < MYFS_SB_FIELDS; i++) {
        // A conversao usa unsigned antes do deslocamento de bits.
        for (unsigned int j = 0; j < sizeof(unsigned int); j++)
            fields[i] |= (unsigned int)sector[i * sizeof(unsigned int) + j]
                         << (j * 8u);
    }
    MyFSSuperblock loaded = {
        fields[0], fields[1], fields[2], fields[3], fields[4],
        fields[5], fields[6], fields[7], fields[8]
    };
    if (!superblockValid(d, &loaded)) return -1;
    *sb = loaded;
    return 0;
}

typedef struct {
    unsigned int lba;
    unsigned int byteIndex;
    unsigned char mask;
    unsigned char data[DISK_SECTORDATASIZE];
} MyFSBitmapSector;

// O indice 0 representa o primeiro bloco de dados, no setor dataStart.
static int bitmapReadBlock(Disk *d, unsigned int block, MyFSBitmapSector *sector) {
    const MyFSSuperblock *sb = &mountedFS.superblock;
    if (!d || d != mountedFS.disk || block >= sb->dataBlocks) return -1;

    sector->lba = sb->bitmapStart + block / MYFS_BLOCKS_PER_BITMAP_SECTOR;
    sector->byteIndex = (block / 8u) % DISK_SECTORDATASIZE;
    sector->mask = 1u << (block % 8u);
    return diskReadSector(d, sector->lba, sector->data);
}

// Retorna 1 para ocupado, 0 para livre e -1 em caso de erro.
static inline int bitmapBlockIsUsed(Disk *d, unsigned int block) {
    MyFSBitmapSector sector;
    if (bitmapReadBlock(d, block, &sector) != 0) return -1;
    return (sector.data[sector.byteIndex] & sector.mask) != 0;
}

// Grava apenas o bit do bloco, preservando os outros bits do setor.
// Retorna 0 em caso de sucesso e -1 em caso de erro.
static inline int bitmapSetBlockUsed(Disk *d, unsigned int block, int used) {
    MyFSBitmapSector sector;
    if (bitmapReadBlock(d, block, &sector) != 0) return -1;

    unsigned char *byte = &sector.data[sector.byteIndex];
    unsigned char updated = used ? *byte | sector.mask : *byte & ~sector.mask;
    if (*byte == updated) return 0;
    *byte = updated;
    return diskWriteSector(d, sector.lba, sector.data);
}

//Funcao para verificacao se o sistema de arquivos está ocioso, ou seja,
//se nao ha quisquer descritores de arquivos em uso atualmente. Retorna
//um positivo se ocioso ou, caso contrario, 0.
int myFSIsIdle (Disk *d) {
    // A tabela de descritores vai complementar esta verificacao.
    return d && d == mountedFS.disk;
}

//Funcao para formatacao de um disco com o novo sistema de arquivos
//com tamanho de blocos igual a blockSize. Retorna o numero total de
//blocos disponiveis no disco, se formatado com sucesso. Caso contrario,
//retorna -1.
int myFSFormat (Disk *d, unsigned int blockSize) {
    if (!d || d == mountedFS.disk || blockSize == 0 ||
        blockSize % DISK_SECTORDATASIZE != 0)
        return -1;

    unsigned long long totalSectors = diskGetNumSectors(d);
    unsigned int inodeStart = inodeAreaBeginSector();
    unsigned int sectorsPerBlock = blockSize / DISK_SECTORDATASIZE;
    unsigned int blocksPerBitmapSector = MYFS_BLOCKS_PER_BITMAP_SECTOR;
    if (totalSectors <= inodeStart || totalSectors - 1 > UINT_MAX)
        return -1;

    // Reserva um setor de i-nodes a cada 16 blocos estimados, no minimo um.
    unsigned int inodeSectors = totalSectors / sectorsPerBlock / 16u;
    if (inodeSectors == 0) inodeSectors = 1;
    // Mantem os offsets em bytes da API de i-nodes dentro do limite.
    if (inodeSectors > UINT_MAX / DISK_SECTORDATASIZE)
        inodeSectors = UINT_MAX / DISK_SECTORDATASIZE;

    unsigned int bitmapStart = inodeStart + inodeSectors;
    if (bitmapStart >= totalSectors) return -1;

    // Cada setor de bitmap cobre um grupo de blocos. A conta inclui o
    // custo do bitmap para descobrir quantos blocos cabem na area restante.
    unsigned long long remainingSectors = totalSectors - bitmapStart;
    unsigned int dataBlocks = remainingSectors * blocksPerBitmapSector /
        ((unsigned long long)sectorsPerBlock * blocksPerBitmapSector + 1);
    if (dataBlocks == 0 || dataBlocks > INT_MAX) return -1;
    unsigned int bitmapSectors = (dataBlocks + blocksPerBitmapSector - 1) /
                                 blocksPerBitmapSector;
    MyFSSuperblock sb = {
        .magic = MYFS_MAGIC,
        .version = MYFS_VERSION,
        .blockSize = blockSize,
        .inodeSectors = inodeSectors,
        .bitmapStart = bitmapStart,
        .bitmapSectors = bitmapSectors,
        .dataStart = bitmapStart + bitmapSectors,
        .dataBlocks = dataBlocks,
        .rootInode = MYFS_ROOT_INODE
    };
    if (!superblockValid(d, &sb)) return -1;

    // Invalida uma formatacao anterior antes de alterar seus metadados.
    unsigned char emptySector[DISK_SECTORDATASIZE] = {0};
    if (diskWriteSector(d, MYFS_SUPERBLOCK_SECTOR, emptySector) != 0)
        return -1;

    Inode *root = inodeCreate(sb.rootInode, d);
    if (!root) return -1;
    inodeSetFileType(root, FILETYPE_DIR);
    inodeSetRefCount(root, 1);
    int result = inodeSave(root);
    free(root);
    if (result != 0) return -1;

    // A busca da API devolve o numero gravado no i-node livre.
    unsigned int inodeCount = inodeSectors * inodeNumInodesPerSector();
    for (unsigned int number = sb.rootInode + 1; number <= inodeCount; number++) {
        Inode *inode = inodeCreate(number, d);
        if (!inode) return -1;
        free(inode);
    }

    // Um bitmap zerado indica que todos os blocos de dados estao livres.
    for (unsigned int sector = sb.bitmapStart; sector < sb.dataStart; sector++) {
        if (diskWriteSector(d, sector, emptySector) != 0) return -1;
    }

    if (superblockSave(d, &sb) != 0) return -1;
    return sb.dataBlocks;
}

//Funcao para montagem/desmontagem do sistema de arquivos, se possível.
//Na montagem (x=1) e' a chance de se fazer inicializacoes, como carregar
//o superbloco na memoria. Na desmontagem (x=0), quaisquer dados pendentes
//de gravacao devem ser persistidos no disco. Retorna um positivo se a
//montagem ou desmontagem foi bem sucedida ou, caso contrario, 0.
int myFSxMount (Disk *d, int x) {
    if (x == 0) {
        if (!myFSIsIdle(d)) return 0;

        // A leitura reposiciona o disco virtual e descarrega a escrita em buffer.
        unsigned char sector[DISK_SECTORDATASIZE];
        if (diskReadSector(d, MYFS_SUPERBLOCK_SECTOR, sector) != 0) return 0;

        mountedFS = (MyFSMount){0};
        return 1;
    }

    if (x != 1 || mountedFS.disk) return 0;

    MyFSSuperblock sb;
    if (superblockLoad(d, &sb) != 0) return 0;

    Inode *root = inodeLoad(sb.rootInode, d);
    if (!root) return 0;
    int validRoot = inodeGetNumber(root) == sb.rootInode &&
                    inodeGetFileType(root) == FILETYPE_DIR &&
                    inodeGetRefCount(root) > 0;
    free(root);
    if (!validRoot) return 0;

    mountedFS = (MyFSMount){.disk = d, .superblock = sb};
    return 1;
}

//Funcao para abertura de um arquivo, a partir do caminho especificado
//em path, no disco montado especificado em d, no modo Read/Write,
//criando o arquivo se nao existir. Retorna um descritor de arquivo,
//em caso de sucesso. Retorna -1, caso contrario.
int myFSOpen (Disk *d, const char *path) {
	return -1;
}
	
//Funcao para a leitura de um arquivo, a partir de um descritor de arquivo
//existente. Os dados devem ser lidos a partir da posicao atual do cursor
//e copiados para buf. Terao tamanho maximo de nbytes. Ao fim, o cursor
//deve ter posicao atualizada para que a proxima operacao ocorra a partir
//do próximo byte apos o ultimo lido. Retorna o numero de bytes
//efetivamente lidos em caso de sucesso ou -1, caso contrario.
int myFSRead (int fd, char *buf, unsigned int nbytes) {
	return -1;
}

//Funcao para a escrita de um arquivo, a partir de um descritor de arquivo
//existente. Os dados de buf sao copiados para o disco a partir da posição
//atual do cursor e terao tamanho maximo de nbytes. Ao fim, o cursor deve
//ter posicao atualizada para que a proxima operacao ocorra a partir do
//proximo byte apos o ultimo escrito. Retorna o numero de bytes
//efetivamente escritos em caso de sucesso ou -1, caso contrario
int myFSWrite (int fd, const char *buf, unsigned int nbytes) {
	return -1;
}

//Funcao para fechar um arquivo, a partir de um descritor de arquivo
//existente. Retorna 0 caso bem sucedido, ou -1 caso contrario
int myFSClose (int fd) {
	return -1;
}

//Funcao para abertura de um diretorio, a partir do caminho
//especificado em path, no disco indicado por d, no modo Read/Write,
//criando o diretorio se nao existir. Retorna um descritor de arquivo,
//em caso de sucesso. Retorna -1, caso contrario.
int myFSOpenDir (Disk *d, const char *path) {
	return -1;
}

//Funcao para a leitura de um diretorio, identificado por um descritor
//de arquivo existente. Os dados lidos correspondem a uma entrada de
//diretorio na posicao atual do cursor no diretorio. O nome da entrada
//e' copiado para filename, como uma string terminada em \0 (max 255+1).
//O numero do inode correspondente 'a entrada e' copiado para inumber.
//Retorna 1 se uma entrada foi lida, 0 se fim de diretorio ou -1 caso
//mal sucedido
int myFSReadDir (int fd, char *filename, unsigned int *inumber) {
	return -1;
}

//Funcao para adicionar uma entrada a um diretorio, identificado por um
//descritor de arquivo existente. A nova entrada tera' o nome indicado
//por filename e apontara' para o numero de i-node indicado por inumber.
//Retorna 0 caso bem sucedido, ou -1 caso contrario.
int myFSLink (int fd, const char *filename, unsigned int inumber) {
	return -1;
}

//Funcao para remover uma entrada existente em um diretorio, 
//identificado por um descritor de arquivo existente. A entrada e'
//identificada pelo nome indicado em filename. Retorna 0 caso bem
//sucedido, ou -1 caso contrario.
int myFSUnlink (int fd, const char *filename) {
	return -1;
}

//Funcao para fechar um diretorio, identificado por um descritor de
//arquivo existente. Retorna 0 caso bem sucedido, ou -1 caso contrario.	
int myFSCloseDir (int fd) {
	return -1;
}

//Funcao para instalar seu sistema de arquivos no S.O., registrando-o junto
//ao virtual FS (vfs). Retorna um identificador unico (slot), caso
//o sistema de arquivos tenha sido registrado com sucesso.
//Caso contrario, retorna -1
int installMyFS (void) {
	return -1;
}
