#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <string.h>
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

typedef struct {
    Disk *disk;            // NULL indica uma entrada livre.
    unsigned int inumber;
    unsigned int type;
    unsigned int offset;
} MyFSDescriptor;

// A VFS do simulador admite um unico sistema de arquivos raiz montado.
typedef struct {
    Disk *disk;
    MyFSSuperblock superblock;
    MyFSDescriptor descriptors[MAX_FDS];
} MyFSMount;

static MyFSMount mountedFS;

// O chamador ja deve ter verificado o i-node e seu tipo. Retorna um
// descritor de 1 a MAX_FDS, com cursor no inicio, ou -1 se falhar.
static inline int allocFD(Disk *d, unsigned int inumber, unsigned int type) {
    const MyFSSuperblock *sb = &mountedFS.superblock;
    if (!d || d != mountedFS.disk || inumber == 0 ||
        inumber > sb->inodeSectors * inodeNumInodesPerSector() ||
        (type != FILETYPE_REGULAR && type != FILETYPE_DIR))
        return -1;

    for (int slot = 0; slot < MAX_FDS; slot++) {
        MyFSDescriptor *descriptor = &mountedFS.descriptors[slot];
        if (descriptor->disk) continue;
        *descriptor = (MyFSDescriptor){.disk = d, .inumber = inumber, .type = type};
        return slot + 1;
    }
    return -1;
}

// Retorna a entrada ativa do tipo solicitado ou NULL.
static inline MyFSDescriptor *getFD(int fd, unsigned int type) {
    if (fd < 1 || fd > MAX_FDS) return NULL;
    MyFSDescriptor *descriptor = &mountedFS.descriptors[fd - 1];
    if (!descriptor->disk || descriptor->type != type) return NULL;
    return descriptor;
}

static inline int releaseFD(int fd, unsigned int type) {
    MyFSDescriptor *descriptor = getFD(fd, type);
    if (!descriptor) return -1;
    *descriptor = (MyFSDescriptor){0};
    return 0;
}

// Com inumber igual a 0, verifica todos os descritores do disco.
static int hasOpenFD(Disk *d, unsigned int inumber) {
    if (!d) return 0;
    for (int slot = 0; slot < MAX_FDS; slot++) {
        const MyFSDescriptor *descriptor = &mountedFS.descriptors[slot];
        if (descriptor->disk == d && (inumber == 0 || descriptor->inumber == inumber))
            return 1;
    }
    return 0;
}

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

// Retorna o indice do primeiro bloco livre ou -1 em caso de erro ou disco cheio.
static int bitmapFindFreeBlock(Disk *d) {
    const MyFSSuperblock *sb = &mountedFS.superblock;
    unsigned char sector[DISK_SECTORDATASIZE];
    for (unsigned int first = 0; first < sb->dataBlocks;
         first += MYFS_BLOCKS_PER_BITMAP_SECTOR) {
        unsigned int lba = sb->bitmapStart + first / MYFS_BLOCKS_PER_BITMAP_SECTOR;
        if (diskReadSector(d, lba, sector) != 0) return -1;

        unsigned int bits = sb->dataBlocks - first;
        if (bits > MYFS_BLOCKS_PER_BITMAP_SECTOR)
            bits = MYFS_BLOCKS_PER_BITMAP_SECTOR;
        for (unsigned int bit = 0; bit < bits; bit++) {
            if ((sector[bit / 8u] & (1u << (bit % 8u))) == 0)
                return first + bit;
        }
    }
    return -1;
}

// Retorna o LBA do primeiro setor do bloco reservado ou 0 se falhar.
static inline unsigned int allocBlock(Disk *d) {
    if (!d || d != mountedFS.disk) return 0;

    int block = bitmapFindFreeBlock(d);
    if (block < 0 || bitmapSetBlockUsed(d, block, 1) != 0) return 0;

    const MyFSSuperblock *sb = &mountedFS.superblock;
    unsigned int sectorsPerBlock = sb->blockSize / DISK_SECTORDATASIZE;
    return sb->dataStart + (unsigned int)block * sectorsPerBlock;
}

// Aceita apenas o LBA inicial de um bloco da area de dados do disco montado.
static int blockIndexFromLBA(Disk *d, unsigned int lba) {
    const MyFSSuperblock *sb = &mountedFS.superblock;
    if (!d || d != mountedFS.disk || lba < sb->dataStart) return -1;

    unsigned int sectorsPerBlock = sb->blockSize / DISK_SECTORDATASIZE;
    unsigned int offset = lba - sb->dataStart;
    unsigned int block = offset / sectorsPerBlock;
    if (offset % sectorsPerBlock != 0 || block >= sb->dataBlocks) return -1;
    return block;
}

// O chamador deve desvincular o bloco do i-node antes de liberar seu LBA.
static inline int freeBlock(Disk *d, unsigned int lba) {
    int block = blockIndexFromLBA(d, lba);
    if (block < 0) return -1;
    return bitmapSetBlockUsed(d, block, 0);
}

// Le um bloco completo em um buffer de blockSize bytes. Retorna 0 em caso
// de sucesso ou -1 em caso de erro. Uma falha pode deixar dados no buffer.
static inline int readBlock(Disk *d, unsigned int lba, void *buffer) {
    if (!buffer || blockIndexFromLBA(d, lba) < 0) return -1;

    unsigned int sectors = mountedFS.superblock.blockSize / DISK_SECTORDATASIZE;
    unsigned char *data = buffer;
    for (unsigned int i = 0; i < sectors; i++) {
        if (diskReadSector(d, lba + i, data) != 0) return -1;
        data += DISK_SECTORDATASIZE;
    }
    return 0;
}

// Escreve blockSize bytes. Retorna 0 em caso de sucesso ou -1 em caso de
// erro. Os setores gravados antes de uma falha podem permanecer alterados.
static inline int writeBlock(Disk *d, unsigned int lba, const void *buffer) {
    if (!buffer || blockIndexFromLBA(d, lba) < 0) return -1;

    unsigned int sectors = mountedFS.superblock.blockSize / DISK_SECTORDATASIZE;
    const unsigned char *data = buffer;
    unsigned char sector[DISK_SECTORDATASIZE];
    for (unsigned int i = 0; i < sectors; i++) {
        memcpy(sector, data, sizeof sector);
        if (diskWriteSector(d, lba + i, sector) != 0) return -1;
        data += DISK_SECTORDATASIZE;
    }
    return 0;
}

static int inodeHasBlocks(Inode *inode) {
    if (inodeGetNextNumber(inode) != 0) return 1;
    for (unsigned int block = 0; block < inodeNumBlockAddresses(); block++) {
        if (inodeGetBlockAddr(inode, block) != 0) return 1;
    }
    return 0;
}

// Reserva o i-node pelo tipo, mesmo sem blocos ou links. O chamador recebe
// o objeto em memoria e deve libera-lo com free() depois de usa-lo.
static inline Inode *allocInode(Disk *d, unsigned int fileType) {
    if (!d || d != mountedFS.disk ||
        (fileType != FILETYPE_REGULAR && fileType != FILETYPE_DIR))
        return NULL;

    const MyFSSuperblock *sb = &mountedFS.superblock;
    unsigned int inodeCount = sb->inodeSectors * inodeNumInodesPerSector();
    for (unsigned int slot = sb->rootInode; slot < inodeCount; slot++) {
        unsigned int number = slot + 1;
        Inode *inode = inodeLoad(number, d);
        if (!inode) return NULL;
        if (inodeGetNumber(inode) == number && inodeGetFileType(inode) == 0 &&
            inodeGetFileSize(inode) == 0 && inodeGetRefCount(inode) == 0 &&
            !inodeHasBlocks(inode)) {
            inodeSetFileType(inode, fileType);
            if (inodeSave(inode) == 0) return inode;
            free(inode);
            return NULL;
        }
        free(inode);
    }
    return NULL;
}

// Valida a cadeia antes de delegar a limpeza recursiva a inodeClear().
static int inodeChainValid(Disk *d, Inode *inode, unsigned int inodeCount) {
    unsigned int next = inodeGetNextNumber(inode);
    unsigned int remaining = inodeCount - 1;
    while (next != 0) {
        if (next <= MYFS_ROOT_INODE || next > inodeCount || remaining == 0)
            return 0;

        Inode *extension = inodeLoad(next, d);
        if (!extension) return 0;
        unsigned int number = inodeGetNumber(extension);
        unsigned int following = inodeGetNextNumber(extension);
        free(extension);
        if (number != next) return 0;
        next = following;
        remaining--;
    }
    return 1;
}

// Libera os i-nodes de um arquivo sem links ou descritores abertos.
// O chamador guarda os LBAs para devolve-los ao bitmap apos a limpeza.
static inline int freeInode(Disk *d, unsigned int number) {
    const MyFSSuperblock *sb = &mountedFS.superblock;
    unsigned int inodeCount = sb->inodeSectors * inodeNumInodesPerSector();
    if (!d || d != mountedFS.disk || number <= sb->rootInode ||
        number > inodeCount || hasOpenFD(d, number))
        return -1;

    Inode *inode = inodeLoad(number, d);
    if (!inode) return -1;
    int result = -1;
    if (inodeGetNumber(inode) == number && inodeGetRefCount(inode) == 0 &&
        inodeChainValid(d, inode, inodeCount))
        result = inodeClear(inode);
    free(inode);
    return result;
}

//Funcao para verificacao se o sistema de arquivos está ocioso, ou seja,
//se nao ha quisquer descritores de arquivos em uso atualmente. Retorna
//um positivo se ocioso ou, caso contrario, 0.
int myFSIsIdle (Disk *d) {
    return d && d == mountedFS.disk && !hasOpenFD(d, 0);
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
// Funcoes do diretorio raiz, feitas pelo integrante 3.
// Procura name na raiz: 1 se achou (preenche *inumber), 0 se nao achou, -1 se erro.
static int dirFindEntry(const char *name, unsigned int *inumber);
// Adiciona "name -> inumber" na raiz: 0 se ok, -1 se erro.
static int dirAddEntry(const char *name, unsigned int inumber);

// Procura um nome na raiz. Cada entrada ocupa um bloco: os primeiros
// MAX_FILENAME_LENGTH + 1 bytes guardam o nome e os quatro bytes seguintes
// guardam o numero do i-node. Um numero zero marca uma entrada removida.
static int dirFindEntry(const char *name, unsigned int *inumber) {
	if (name == NULL || inumber == NULL || name[0] == '\0' ||
	    strlen(name) > MAX_FILENAME_LENGTH || strchr(name, '/') != NULL ||
	    mountedFS.disk == NULL)
		return -1;

	Disk *d = mountedFS.disk;
	Inode *root = inodeLoad(mountedFS.superblock.rootInode, d);
	if (root == NULL || inodeGetFileType(root) != FILETYPE_DIR) {
		free(root);
		return -1;
	}

	unsigned int blockSize = mountedFS.superblock.blockSize;
	unsigned int entries = inodeGetFileSize(root) / blockSize;
	if (inodeGetFileSize(root) % blockSize != 0) entries++;
	unsigned char *block = malloc(blockSize);
	if (block == NULL) {
		free(root);
		return -1;
	}

	for (unsigned int i = 0; i < entries; i++) {
		unsigned int lba = inodeGetBlockAddr(root, i);
		if (lba == 0 || readBlock(d, lba, block) != 0) {
			free(block);
			free(root);
			return -1;
		}

		unsigned int number;
		char2ul(block + MAX_FILENAME_LENGTH + 1, &number);
		if (number != 0 && strcmp((char *)block, name) == 0) {
			*inumber = number;
			free(block);
			free(root);
			return 1;
		}
	}

	free(block);
	free(root);
	return 0;
}

// Adiciona uma entrada nova na raiz, reutilizando uma entrada removida quando
// possivel. O contador de referencias do i-node e atualizado pelo chamador.
static int dirAddEntry(const char *name, unsigned int inumber) {
	if (name == NULL || inumber == 0 || name[0] == '\0' ||
	    strlen(name) > MAX_FILENAME_LENGTH || strchr(name, '/') != NULL ||
	    mountedFS.disk == NULL)
		return -1;

	unsigned int foundNumber;
	if (dirFindEntry(name, &foundNumber) != 0) return -1;

	Disk *d = mountedFS.disk;
	Inode *file = inodeLoad(inumber, d);
	if (file == NULL || inodeGetFileType(file) != FILETYPE_REGULAR) {
		free(file);
		return -1;
	}
	free(file);

	Inode *root = inodeLoad(mountedFS.superblock.rootInode, d);
	if (root == NULL || inodeGetFileType(root) != FILETYPE_DIR) {
		free(root);
		return -1;
	}

	unsigned int blockSize = mountedFS.superblock.blockSize;
	unsigned int entries = inodeGetFileSize(root) / blockSize;
	if (inodeGetFileSize(root) % blockSize != 0) entries++;
	unsigned char *block = malloc(blockSize);
	if (block == NULL) {
		free(root);
		return -1;
	}

	unsigned int slot = entries;
	for (unsigned int i = 0; i < entries; i++) {
		unsigned int lba = inodeGetBlockAddr(root, i);
		if (lba == 0 || readBlock(d, lba, block) != 0) {
			free(block);
			free(root);
			return -1;
		}
		unsigned int number;
		char2ul(block + MAX_FILENAME_LENGTH + 1, &number);
		if (number == 0) {
			slot = i;
			break;
		}
	}

	unsigned int lba;
	if (slot == entries) {
		lba = allocBlock(d);
		if (lba == 0 || inodeAddBlock(root, lba) != 0) {
			if (lba != 0) freeBlock(d, lba);
			free(block);
			free(root);
			return -1;
		}
		inodeSetFileSize(root, (entries + 1) * blockSize);
		if (inodeSave(root) != 0) {
			free(block);
			free(root);
			return -1;
		}
	} else {
		lba = inodeGetBlockAddr(root, slot);
	}

	memset(block, 0, blockSize);
	strcpy((char *)block, name);
	ul2char(inumber, block + MAX_FILENAME_LENGTH + 1);
	int result = writeBlock(d, lba, block);
	free(block);
	free(root);
	return result;
}

int myFSOpen (Disk *d, const char *path) {
	// Confere o disco e o caminho.
	if (d == NULL) return -1;
	if (d != mountedFS.disk) return -1;
	if (path == NULL) return -1;

	// So existe o diretorio raiz: o caminho tem que ser "/nome".
	if (path[0] != '/') return -1;
	const char *name = path + 1;

	// O nome nao pode ser vazio, passar de 255 caracteres nem ter outra "/".
	unsigned int length = strlen(name);
	if (length == 0) return -1;
	if (length > MAX_FILENAME_LENGTH) return -1;
	if (strchr(name, '/') != NULL) return -1;

	// Procura o nome no diretorio raiz.
	unsigned int inumber = 0;
	int found = dirFindEntry(name, &inumber);
	if (found == -1) return -1;

	if (found == 0) {
		// Nao existe: cria o arquivo.
		// Pega um i-node livre, ja marcado como arquivo regular.
		Inode *inode = allocInode(d, FILETYPE_REGULAR);
		if (inode == NULL) return -1;
		inumber = inodeGetNumber(inode);

		// Coloca o nome na raiz. Se falhar, devolve o i-node.
		if (dirAddEntry(name, inumber) != 0) {
			free(inode);
			freeInode(d, inumber);
			return -1;
		}

		// Agora um nome aponta para o i-node: refCount = 1.
		inodeSetRefCount(inode, 1);
		int saved = inodeSave(inode);
		free(inode);
		if (saved != 0) return -1;
	}

	// Entrega o descritor, com o cursor no inicio do arquivo.
	return allocFD(d, inumber, FILETYPE_REGULAR);
}
	
//Funcao para a leitura de um arquivo, a partir de um descritor de arquivo
//existente. Os dados devem ser lidos a partir da posicao atual do cursor
//e copiados para buf. Terao tamanho maximo de nbytes. Ao fim, o cursor
//deve ter posicao atualizada para que a proxima operacao ocorra a partir
//do próximo byte apos o ultimo lido. Retorna o numero de bytes
//efetivamente lidos em caso de sucesso ou -1, caso contrario.
int myFSRead (int fd, char *buf, unsigned int nbytes) {
	// Confere o descritor e os parametros.
	MyFSDescriptor *descriptor = getFD(fd, FILETYPE_REGULAR);
	if (descriptor == NULL) return -1;
	if (buf == NULL) return -1;
	if (nbytes == 0) return 0;

	Disk *d = descriptor->disk;
	unsigned int blockSize = mountedFS.superblock.blockSize;

	// Carrega o i-node do arquivo.
	Inode *inode = inodeLoad(descriptor->inumber, d);
	if (inode == NULL) return -1;

	// Cursor no fim do arquivo: nao ha mais nada para ler.
	unsigned int size = inodeGetFileSize(inode);
	if (descriptor->offset >= size) {
		free(inode);
		return 0;
	}

	// Nao da para ler alem do fim: corta o pedido para o que sobra.
	// Ex.: arquivo de 10 bytes, cursor 8, pediu 4 -> le so 2.
	unsigned int remaining = size - descriptor->offset;
	if (nbytes > remaining) nbytes = remaining;

	// Memoria para um bloco: o disco so le blocos inteiros.
	unsigned char *block = malloc(blockSize);
	if (block == NULL) {
		free(inode);
		return -1;
	}

	// Le um pedaco por bloco ate acabar.
	unsigned int bytesRead = 0;
	while (bytesRead < nbytes) {
		// Qual bloco do arquivo e qual byte dentro dele.
		// Ex.: blocos de 512, cursor 700 -> bloco 1, byte 188.
		unsigned int blockNum = descriptor->offset / blockSize;
		unsigned int pos = descriptor->offset % blockSize;

		// Quanto ler deste bloco.
		unsigned int chunk = blockSize - pos;
		if (chunk > nbytes - bytesRead) chunk = nbytes - bytesRead;

		// Le o bloco inteiro e copia so o trecho pedido para buf.
		// O bloco sempre existe, porque nunca lemos alem do tamanho.
		unsigned int lba = inodeGetBlockAddr(inode, blockNum);
		if (readBlock(d, lba, block) != 0) break;
		memcpy(buf + bytesRead, block + pos, chunk);

		// Avanca o cursor e o contador.
		descriptor->offset += chunk;
		bytesRead += chunk;
	}

	free(block);
	free(inode);

	// Se a leitura falhou no meio, o que ja foi lido vale.
	if (bytesRead == 0) return -1;
	return bytesRead;
}

//Funcao para a escrita de um arquivo, a partir de um descritor de arquivo
//existente. Os dados de buf sao copiados para o disco a partir da posição
//atual do cursor e terao tamanho maximo de nbytes. Ao fim, o cursor deve
//ter posicao atualizada para que a proxima operacao ocorra a partir do
//proximo byte apos o ultimo escrito. Retorna o numero de bytes
//efetivamente escritos em caso de sucesso ou -1, caso contrario
int myFSWrite (int fd, const char *buf, unsigned int nbytes) {
	// Confere o descritor e os parametros.
	MyFSDescriptor *descriptor = getFD(fd, FILETYPE_REGULAR);
	if (descriptor == NULL) return -1;
	if (buf == NULL) return -1;
	if (nbytes == 0) return 0;

	Disk *d = descriptor->disk;
	unsigned int blockSize = mountedFS.superblock.blockSize;

	// Carrega o i-node do arquivo.
	Inode *inode = inodeLoad(descriptor->inumber, d);
	if (inode == NULL) return -1;

	// Memoria para um bloco: o disco so le e grava blocos inteiros.
	unsigned char *block = malloc(blockSize);
	if (block == NULL) {
		free(inode);
		return -1;
	}

	// Quantos blocos o arquivo ja tem (divisao arredondando para cima).
	// Contamos pelo tamanho porque o inodeGetBlockAddr trava se pedirmos
	// um bloco que nao existe a partir do 9o (erro no inode.c).
	unsigned int size = inodeGetFileSize(inode);
	unsigned int fileBlocks = size / blockSize;
	if (size % blockSize != 0) fileBlocks++;

	// Escreve um pedaco por bloco ate acabar.
	unsigned int written = 0;
	while (written < nbytes) {
		// Qual bloco do arquivo e qual byte dentro dele.
		// Ex.: blocos de 512, cursor 700 -> bloco 1, byte 188.
		unsigned int blockNum = descriptor->offset / blockSize;
		unsigned int pos = descriptor->offset % blockSize;

		// Quanto cabe neste bloco.
		unsigned int chunk = blockSize - pos;
		if (chunk > nbytes - written) chunk = nbytes - written;

		if (blockNum < fileBlocks) {
			// Bloco ja existe: le, troca so o trecho e grava de volta.
			unsigned int lba = inodeGetBlockAddr(inode, blockNum);
			if (readBlock(d, lba, block) != 0) break;
			memcpy(block + pos, buf + written, chunk);
			if (writeBlock(d, lba, block) != 0) break;
		} else {
			// Arquivo cresceu: pega um bloco livre e comeca zerado.
			unsigned int lba = allocBlock(d);
			if (lba == 0) break;
			memset(block, 0, blockSize);
			memcpy(block + pos, buf + written, chunk);

			// Grava primeiro e so depois liga o bloco ao i-node.
			// Se falhar, devolve o bloco ao bitmap.
			if (writeBlock(d, lba, block) != 0) {
				freeBlock(d, lba);
				break;
			}
			if (inodeAddBlock(inode, lba) != 0) {
				freeBlock(d, lba);
				break;
			}
			fileBlocks++;
		}

		// Avanca o cursor e o contador.
		descriptor->offset += chunk;
		written += chunk;
	}

	// Se o disco encheu no meio, o que ja foi gravado vale.
	int result = -1;
	if (written > 0) result = written;

	// Se o cursor passou do fim, o arquivo cresceu: atualiza o tamanho.
	if (descriptor->offset > size) {
		inodeSetFileSize(inode, descriptor->offset);
		if (inodeSave(inode) != 0) result = -1;
	}

	free(block);
	free(inode);
	return result;
}

//Funcao para fechar um arquivo, a partir de um descritor de arquivo
//existente. Retorna 0 caso bem sucedido, ou -1 caso contrario
int myFSClose (int fd) {
	// Libera a posicao do descritor na tabela (0 se ok, -1 se invalido).
	// Nao ha nada para salvar: o myFSWrite ja grava tudo na hora.
	return releaseFD(fd, FILETYPE_REGULAR);
}

//Funcao para abertura de um diretorio, a partir do caminho
//especificado em path, no disco indicado por d, no modo Read/Write,
//criando o diretorio se nao existir. Retorna um descritor de arquivo,
//em caso de sucesso. Retorna -1, caso contrario.
int myFSOpenDir (Disk *d, const char *path) {
	if (d == NULL || d != mountedFS.disk || path == NULL || strcmp(path, "/") != 0)
		return -1;

	Inode *root = inodeLoad(mountedFS.superblock.rootInode, d);
	if (root == NULL || inodeGetFileType(root) != FILETYPE_DIR) {
		free(root);
		return -1;
	}
	free(root);
	return allocFD(d, mountedFS.superblock.rootInode, FILETYPE_DIR);
}

//Funcao para a leitura de um diretorio, identificado por um descritor
//de arquivo existente. Os dados lidos correspondem a uma entrada de
//diretorio na posicao atual do cursor no diretorio. O nome da entrada
//e' copiado para filename, como uma string terminada em \0 (max 255+1).
//O numero do inode correspondente 'a entrada e' copiado para inumber.
//Retorna 1 se uma entrada foi lida, 0 se fim de diretorio ou -1 caso
//mal sucedido
int myFSReadDir (int fd, char *filename, unsigned int *inumber) {
	MyFSDescriptor *descriptor = getFD(fd, FILETYPE_DIR);
	if (descriptor == NULL || filename == NULL || inumber == NULL) return -1;
	if (descriptor->inumber != mountedFS.superblock.rootInode) return -1;

	Inode *root = inodeLoad(descriptor->inumber, descriptor->disk);
	if (root == NULL || inodeGetFileType(root) != FILETYPE_DIR) {
		free(root);
		return -1;
	}
	unsigned int blockSize = mountedFS.superblock.blockSize;
	unsigned int entries = inodeGetFileSize(root) / blockSize;
	if (inodeGetFileSize(root) % blockSize != 0) entries++;
	unsigned char *block = malloc(blockSize);
	if (block == NULL) {
		free(root);
		return -1;
	}

	int result = 0;
	while (descriptor->offset < entries) {
		unsigned int lba = inodeGetBlockAddr(root, descriptor->offset);
		descriptor->offset++;
		if (lba == 0 || readBlock(descriptor->disk, lba, block) != 0) {
			result = -1;
			break;
		}

		char2ul(block + MAX_FILENAME_LENGTH + 1, inumber);
		if (*inumber == 0) continue;
		memcpy(filename, block, MAX_FILENAME_LENGTH + 1);
		filename[MAX_FILENAME_LENGTH] = '\0';
		result = 1;
		break;
	}

	free(block);
	free(root);
	return result;
}

//Funcao para adicionar uma entrada a um diretorio, identificado por um
//descritor de arquivo existente. A nova entrada tera' o nome indicado
//por filename e apontara' para o numero de i-node indicado por inumber.
//Retorna 0 caso bem sucedido, ou -1 caso contrario.
int myFSLink (int fd, const char *filename, unsigned int inumber) {
	MyFSDescriptor *directory = getFD(fd, FILETYPE_DIR);
	if (directory == NULL || filename == NULL || inumber == 0)
		return -1;
	if (directory->inumber != mountedFS.superblock.rootInode ||
	    filename[0] == '\0' || strlen(filename) > MAX_FILENAME_LENGTH ||
	    strchr(filename, '/') != NULL)
		return -1;

	Disk *d = directory->disk;
	Inode *target = inodeLoad(inumber, d);
	if (target == NULL) return -1;
	if (inodeGetNumber(target) != inumber ||
	    inodeGetFileType(target) != FILETYPE_REGULAR ||
	    inodeGetRefCount(target) == UINT_MAX) {
		free(target);
		return -1;
	}

	unsigned int oldRefCount = inodeGetRefCount(target);
	inodeSetRefCount(target, oldRefCount + 1);
	if (inodeSave(target) != 0) {
		free(target);
		return -1;
	}
	free(target);

	if (dirAddEntry(filename, inumber) != 0) {
		target = inodeLoad(inumber, d);
		if (target != NULL) {
			inodeSetRefCount(target, oldRefCount);
			inodeSave(target);
			free(target);
		}
		return -1;
	}
	return 0;
}

//Funcao para remover uma entrada existente em um diretorio, 
//identificado por um descritor de arquivo existente. A entrada e'
//identificada pelo nome indicado em filename. Retorna 0 caso bem
//sucedido, ou -1 caso contrario.
int myFSUnlink (int fd, const char *filename) {
	MyFSDescriptor *directory = getFD(fd, FILETYPE_DIR);
	if (directory == NULL || filename == NULL ||
	    directory->inumber != mountedFS.superblock.rootInode ||
	    filename[0] == '\0' || strlen(filename) > MAX_FILENAME_LENGTH ||
	    strchr(filename, '/') != NULL)
		return -1;

	Disk *d = directory->disk;
	unsigned int inumber;
	if (dirFindEntry(filename, &inumber) != 1 || hasOpenFD(d, inumber))
		return -1;

	Inode *file = inodeLoad(inumber, d);
	if (file == NULL || inodeGetFileType(file) != FILETYPE_REGULAR ||
	    inodeGetRefCount(file) == 0) {
		free(file);
		return -1;
	}

	unsigned int refCount = inodeGetRefCount(file);
	unsigned int blockSize = mountedFS.superblock.blockSize;
	unsigned int fileSize = inodeGetFileSize(file);
	unsigned int blockCount = fileSize / blockSize;
	if (fileSize % blockSize != 0) blockCount++;
	unsigned int *blocks = NULL;
	if (refCount == 1 && blockCount > 0) {
		blocks = malloc(blockCount * sizeof(unsigned int));
		if (blocks == NULL) {
			free(file);
			return -1;
		}
		for (unsigned int i = 0; i < blockCount; i++) {
			blocks[i] = inodeGetBlockAddr(file, i);
			if (blocks[i] == 0) {
				free(blocks);
				free(file);
				return -1;
			}
		}
	}

	Inode *root = inodeLoad(mountedFS.superblock.rootInode, d);
	if (root == NULL) {
		free(blocks);
		free(file);
		return -1;
	}
	unsigned int entries = inodeGetFileSize(root) / blockSize;
	if (inodeGetFileSize(root) % blockSize != 0) entries++;
	unsigned char *block = malloc(blockSize);
	if (block == NULL) {
		free(root);
		free(blocks);
		free(file);
		return -1;
	}

	unsigned int lba = 0;
	int foundEntry = 0;
	for (unsigned int i = 0; i < entries; i++) {
		lba = inodeGetBlockAddr(root, i);
		if (lba == 0 || readBlock(d, lba, block) != 0) {
			lba = 0;
			break;
		}
		unsigned int number;
		char2ul(block + MAX_FILENAME_LENGTH + 1, &number);
		if (number == inumber && strcmp((char *)block, filename) == 0) {
			foundEntry = 1;
			break;
		}
		lba = 0;
	}
	if (!foundEntry) {
		free(block);
		free(root);
		free(blocks);
		free(file);
		return -1;
	}

	memset(block, 0, MAX_FILENAME_LENGTH + 1 + sizeof(unsigned int));
	inodeSetRefCount(file, refCount - 1);
	if (inodeSave(file) != 0 || writeBlock(d, lba, block) != 0) {
		inodeSetRefCount(file, refCount);
		inodeSave(file);
		free(block);
		free(root);
		free(blocks);
		free(file);
		return -1;
	}

	free(block);
	free(root);
	free(file);
	if (refCount == 1) {
		if (freeInode(d, inumber) != 0) {
			free(blocks);
			return -1;
		}
		for (unsigned int i = 0; i < blockCount; i++) {
			if (freeBlock(d, blocks[i]) != 0) {
				free(blocks);
				return -1;
			}
		}
	}
	free(blocks);
	return 0;
}

//Funcao para fechar um diretorio, identificado por um descritor de
//arquivo existente. Retorna 0 caso bem sucedido, ou -1 caso contrario.	
int myFSCloseDir (int fd) {
	return releaseFD(fd, FILETYPE_DIR);
}

//Funcao para instalar seu sistema de arquivos no S.O., registrando-o junto
//ao virtual FS (vfs). Retorna um identificador unico (slot), caso
//o sistema de arquivos tenha sido registrado com sucesso.
//Caso contrario, retorna -1
int installMyFS (void) {
    // A VFS guarda o ponteiro para a tabela durante a execucao do simulador.
    static FSInfo myFSInfo = {
        .fsid = 1,
        .fsname = "MyFS",
        .isidleFn = myFSIsIdle,
        .formatFn = myFSFormat,
        .xMountFn = myFSxMount,
        .openFn = myFSOpen,
        .readFn = myFSRead,
        .writeFn = myFSWrite,
        .closeFn = myFSClose,
        .opendirFn = myFSOpenDir,
        .readdirFn = myFSReadDir,
        .linkFn = myFSLink,
        .unlinkFn = myFSUnlink,
        .closedirFn = myFSCloseDir
    };
    return vfsRegisterFS(&myFSInfo);
}
