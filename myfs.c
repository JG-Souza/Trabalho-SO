#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <string.h>
#include "myfs.h"
#include "vfs.h"
#include "inode.h"
#include "util.h"

// O setor 0 fica reservado. O setor 1 guarda o superbloco.
// A partir do setor 2 vêm os i-nodes, o bitmap e os blocos de dados.
#define MYFS_SUPERBLOCK_SECTOR 1u
#define MYFS_MAGIC 0x4D594653u
#define MYFS_VERSION 1u
#define MYFS_ROOT_INODE 1u
#define MYFS_BLOCKS_PER_BITMAP_SECTOR (DISK_SECTORDATASIZE * 8u)

typedef struct {
    unsigned int magic;
    unsigned int version;
    unsigned int blockSize;       // Bytes por bloco
    unsigned int inodeSectors;    // Setores reservados aos i-nodes
    unsigned int bitmapStart;     // Primeiro setor do bitmap
    unsigned int bitmapSectors;   // Setores do bitmap
    unsigned int dataStart;       // Primeiro setor da área de dados
    unsigned int dataBlocks;      // Blocos da área de dados
    unsigned int rootInode;       // Número do i-node da raiz
} MyFSSuperblock;

#define MYFS_SB_FIELDS 9u

typedef struct {
    Disk *disk;            // NULL indica um descritor livre.
    unsigned int inumber;
    unsigned int type;
    unsigned int offset;
} MyFSDescriptor;

// O simulador mantém um único disco montado como raiz.
typedef struct {
    Disk *disk;
    MyFSSuperblock superblock;
    MyFSDescriptor descriptors[MAX_FDS];
} MyFSMount;

static MyFSMount mountedFS;

// O chamador já verificou o i-node. O descritor começa em 1 e o cursor começa em 0.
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

// Confere se o descritor está em uso e corresponde ao tipo de arquivo esperado.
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

// Com inumber igual a 0, procura qualquer descritor aberto no disco.
static int hasOpenFD(Disk *d, unsigned int inumber) {
    if (!d) return 0;
    for (int slot = 0; slot < MAX_FDS; slot++) {
        const MyFSDescriptor *descriptor = &mountedFS.descriptors[slot];
        if (descriptor->disk == d && (inumber == 0 || descriptor->inumber == inumber))
            return 1;
    }
    return 0;
}

// Confere se as regiões são contíguas, se cabem no disco e se o bitmap cobre todos os blocos.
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

// Grava os campos separadamente para que o formato em disco não dependa da estrutura em memória.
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

// Só entrega o superbloco lido depois de conferir os campos.
static int superblockLoad(Disk *d, MyFSSuperblock *sb) {
    unsigned char sector[DISK_SECTORDATASIZE];
    unsigned int fields[MYFS_SB_FIELDS] = {0};
    if (!d || !sb || diskReadSector(d, MYFS_SUPERBLOCK_SECTOR, sector) != 0)
        return -1;
    for (unsigned int i = 0; i < MYFS_SB_FIELDS; i++) {
        // O cast para unsigned evita deslocar um valor com sinal.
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

// O bit 0 corresponde ao primeiro bloco de dados, que começa no setor dataStart.
static int bitmapReadBlock(Disk *d, unsigned int block, MyFSBitmapSector *sector) {
    const MyFSSuperblock *sb = &mountedFS.superblock;
    if (!d || d != mountedFS.disk || block >= sb->dataBlocks) return -1;

    sector->lba = sb->bitmapStart + block / MYFS_BLOCKS_PER_BITMAP_SECTOR;
    sector->byteIndex = (block / 8u) % DISK_SECTORDATASIZE;
    sector->mask = 1u << (block % 8u);
    return diskReadSector(d, sector->lba, sector->data);
}

// Retorna 1 se o bloco está ocupado, 0 se está livre e -1 em caso de erro.
static inline int bitmapBlockIsUsed(Disk *d, unsigned int block) {
    MyFSBitmapSector sector;
    if (bitmapReadBlock(d, block, &sector) != 0) return -1;
    return (sector.data[sector.byteIndex] & sector.mask) != 0;
}

// Altera o bit do bloco e grava o setor, preservando os bits vizinhos.
static inline int bitmapSetBlockUsed(Disk *d, unsigned int block, int used) {
    MyFSBitmapSector sector;
    if (bitmapReadBlock(d, block, &sector) != 0) return -1;

    unsigned char *byte = &sector.data[sector.byteIndex];
    unsigned char updated = used ? *byte | sector.mask : *byte & ~sector.mask;
    if (*byte == updated) return 0;
    *byte = updated;
    return diskWriteSector(d, sector.lba, sector.data);
}

// Procura um bit livre por setor, até o último bloco da área de dados.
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

// Reserva o primeiro bloco livre e retorna seu setor inicial. Zero indica falha.
static inline unsigned int allocBlock(Disk *d) {
    if (!d || d != mountedFS.disk) return 0;

    int block = bitmapFindFreeBlock(d);
    if (block < 0 || bitmapSetBlockUsed(d, block, 1) != 0) return 0;

    const MyFSSuperblock *sb = &mountedFS.superblock;
    unsigned int sectorsPerBlock = sb->blockSize / DISK_SECTORDATASIZE;
    return sb->dataStart + (unsigned int)block * sectorsPerBlock;
}

// Converte o setor inicial de um bloco de dados no índice usado pelo bitmap.
static int blockIndexFromLBA(Disk *d, unsigned int lba) {
    const MyFSSuperblock *sb = &mountedFS.superblock;
    if (!d || d != mountedFS.disk || lba < sb->dataStart) return -1;

    unsigned int sectorsPerBlock = sb->blockSize / DISK_SECTORDATASIZE;
    unsigned int offset = lba - sb->dataStart;
    unsigned int block = offset / sectorsPerBlock;
    if (offset % sectorsPerBlock != 0 || block >= sb->dataBlocks) return -1;
    return block;
}

// Libera o bloco no bitmap. O chamador deve antes remover a referência do i-node.
static inline int freeBlock(Disk *d, unsigned int lba) {
    int block = blockIndexFromLBA(d, lba);
    if (block < 0) return -1;
    return bitmapSetBlockUsed(d, block, 0);
}

// Lê um bloco setor por setor. Se houver erro, o buffer pode já conter os setores anteriores.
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

// Escreve um bloco setor por setor. Uma falha pode deixar parte do bloco gravada.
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

static int inodeIsFree(Inode *inode) {
    return inodeGetFileType(inode) == 0 && inodeGetFileSize(inode) == 0 &&
           inodeGetRefCount(inode) == 0 && !inodeHasBlocks(inode);
}

static Inode *findFreeInode(Disk *d, unsigned int first) {
    const MyFSSuperblock *sb = &mountedFS.superblock;
    unsigned int inodeCount = sb->inodeSectors * inodeNumInodesPerSector();
    for (unsigned int slot = first - 1; slot < inodeCount; slot++) {
        unsigned int number = slot + 1;
        Inode *inode = inodeLoad(number, d);
        if (!inode) return NULL;
        if (inodeGetNumber(inode) == number && inodeIsFree(inode)) return inode;
        free(inode);
    }
    return NULL;
}

// Marca o i-node como ocupado pelo tipo. O chamador libera o objeto em memória com free().
static inline Inode *allocInode(Disk *d, unsigned int fileType) {
    if (!d || d != mountedFS.disk ||
        (fileType != FILETYPE_REGULAR && fileType != FILETYPE_DIR))
        return NULL;

    Inode *inode = findFreeInode(d, mountedFS.superblock.rootInode + 1);
    if (!inode) return NULL;
    inodeSetFileType(inode, fileType);
    if (inodeSave(inode) == 0) return inode;
    free(inode);
    return NULL;
}

// Limita a busca à área de i-nodes e evita seguir um ciclo ao limpar a cadeia.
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

// Limpa um i-node sem nomes nem descritores abertos. O chamador cuida dos blocos no bitmap.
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

// Um arquivo vazio já reserva um bloco para a API não confundir seu i-node com um i-node livre.
static unsigned int reserveFirstBlock(Disk *d, Inode *inode) {
    unsigned char *empty = calloc(1, mountedFS.superblock.blockSize);
    if (!empty) return 0;

    unsigned int lba = allocBlock(d);
    if (lba != 0 && (writeBlock(d, lba, empty) != 0 || inodeAddBlock(inode, lba) != 0)) {
        freeBlock(d, lba);
        lba = 0;
    }
    free(empty);
    return lba;
}

// As extensões do simulador guardam 14 endereços. Antes de criar outra,
// verificamos se há um i-node livre dentro da área reservada.
static int appendBlock(Disk *d, Inode *inode, unsigned int index, unsigned int lba) {
    unsigned int direct = inodeNumBlockAddresses();
    if (index < direct || (index - direct) % 14u != 0)
        return inodeAddBlock(inode, lba);

    unsigned int count = mountedFS.superblock.inodeSectors * inodeNumInodesPerSector();
    unsigned int last = inodeGetNumber(inode);
    unsigned int next = inodeGetNextNumber(inode);
    while (next != 0) {
        if (next <= last || next > count) return -1;
        Inode *extension = inodeLoad(next, d);
        if (!extension) return -1;
        last = next;
        next = inodeGetNextNumber(extension);
        free(extension);
    }

    if (last >= count) return -1;
    Inode *available = findFreeInode(d, last + 1);
    if (!available) return -1;
    unsigned int freeNumber = inodeGetNumber(available);
    free(available);

    for (unsigned int slot = last; slot < freeNumber - 1; slot++) {
        Inode *candidate = inodeLoad(slot + 1, d);
        if (!candidate) return -1;
        if (inodeGetBlockAddr(candidate, 0) == 0) {
            // Em discos antigos, protege um arquivo vazio antes que a API reutilize seu i-node.
            if (inodeGetNumber(candidate) != slot + 1 ||
                inodeGetFileType(candidate) != FILETYPE_REGULAR ||
                inodeGetFileSize(candidate) != 0 || inodeHasBlocks(candidate) ||
                reserveFirstBlock(d, candidate) == 0) {
                free(candidate);
                return -1;
            }
        }
        free(candidate);
    }
    return inodeAddBlock(inode, lba);
}

// O disco montado está ocioso quando todos os descritores estão fechados.
int myFSIsIdle (Disk *d) {
    return d && d == mountedFS.disk && !hasOpenFD(d, 0);
}

// Formata um disco desmontado e retorna sua capacidade em blocos de dados ou -1.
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

    // Reserva pelo menos um setor de i-nodes, usando um setor para cada 16 blocos estimados.
    unsigned int inodeSectors = totalSectors / sectorsPerBlock / 16u;
    if (inodeSectors == 0) inodeSectors = 1;
    // Mantém o cálculo das posições dos i-nodes dentro do limite de unsigned int.
    if (inodeSectors > UINT_MAX / DISK_SECTORDATASIZE)
        inodeSectors = UINT_MAX / DISK_SECTORDATASIZE;

    unsigned int bitmapStart = inodeStart + inodeSectors;
    if (bitmapStart >= totalSectors) return -1;

    // Cada bloco ocupa setores de dados e precisa de um bit no bitmap.
    // A conta reserva espaço para os dois na parte restante do disco.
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

    // Invalida o superbloco antigo para impedir a montagem se a formatação parar no meio.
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

    // Grava o número de cada i-node livre, pois a busca do simulador usa esse número.
    unsigned int inodeCount = inodeSectors * inodeNumInodesPerSector();
    for (unsigned int number = sb.rootInode + 1; number <= inodeCount; number++) {
        Inode *inode = inodeCreate(number, d);
        if (!inode) return -1;
        free(inode);
    }

    // Começa com todos os blocos de dados livres.
    for (unsigned int sector = sb.bitmapStart; sector < sb.dataStart; sector++) {
        if (diskWriteSector(d, sector, emptySector) != 0) return -1;
    }

    if (superblockSave(d, &sb) != 0) return -1;
    return sb.dataBlocks;
}

// Monta com x=1 e desmonta com x=0. Retorna 1 em caso de sucesso e 0 em caso de falha.
int myFSxMount (Disk *d, int x) {
    if (x == 0) {
        if (!myFSIsIdle(d)) return 0;

        // A leitura reposiciona o arquivo do disco virtual e força a gravação pendente no buffer.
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

// A busca na raiz retorna 1 se achar o nome, 0 se ele estiver ausente
// e -1 em caso de erro.
static int dirFindEntry(const char *name, unsigned int *inumber);
// A inserção associa o nome ao i-node e retorna 0 ou -1.
static int dirAddEntry(const char *name, unsigned int inumber);

// Cada entrada da raiz ocupa um bloco. O nome, incluindo o byte nulo,
// fica em um campo de 256 bytes, seguido do número do i-node. Zero indica uma entrada livre.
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

// Reaproveita uma entrada livre quando possível. O chamador atualiza a contagem de referências.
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

	memset(block, 0, blockSize);
	strcpy((char *)block, name);
	ul2char(inumber, block + MAX_FILENAME_LENGTH + 1);

	int result = -1;
	if (slot == entries) {
		if (entries < UINT_MAX / blockSize) {
			unsigned int lba = allocBlock(d);
			if (lba != 0 && writeBlock(d, lba, block) == 0 &&
			    appendBlock(d, root, slot, lba) == 0) {
				inodeSetFileSize(root, (entries + 1) * blockSize);
				result = inodeSave(root);
			} else if (lba != 0) {
				freeBlock(d, lba);
			}
		}
	} else {
		result = writeBlock(d, inodeGetBlockAddr(root, slot), block);
	}
	free(block);
	free(root);
	return result;
}

// Desfaz a criacao de um arquivo que deu errado no meio do caminho:
// limpa o i-node e devolve o bloco reservado ao bitmap.
static void undoCreate(Disk *d, Inode *inode, unsigned int lba) {
	inodeClear(inode);
	freeBlock(d, lba);
	free(inode);
}

// Abre o arquivo /nome da raiz, criando-o se nao existir.
// Retorna o descritor ou -1.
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

	// Ja existe: so entrega o descritor.
	if (found == 1) return allocFD(d, inumber, FILETYPE_REGULAR);

	// Nao existe: cria o arquivo. Pega um i-node livre.
	Inode *inode = allocInode(d, FILETYPE_REGULAR);
	if (inode == NULL) return -1;
	inumber = inodeGetNumber(inode);

	// Todo arquivo novo ja nasce com um bloco, mesmo vazio. Sem isso, o
	// inodeFindFreeInode do professor acha que o i-node esta livre e pode
	// usa-lo como extensao de outro arquivo (erro no inode.c).
	unsigned int lba = reserveFirstBlock(d, inode);
	if (lba == 0) {
		inodeClear(inode);
		free(inode);
		return -1;
	}

	// Um nome vai apontar para o i-node: refCount = 1.
	inodeSetRefCount(inode, 1);
	if (inodeSave(inode) != 0) {
		undoCreate(d, inode, lba);
		return -1;
	}

	// Coloca o nome na raiz.
	if (dirAddEntry(name, inumber) != 0) {
		undoCreate(d, inode, lba);
		return -1;
	}
	free(inode);

	// Entrega o descritor, com o cursor no inicio do arquivo.
	return allocFD(d, inumber, FILETYPE_REGULAR);
}

// Le ate nbytes a partir do cursor. Retorna quantos bytes leu,
// 0 no fim do arquivo ou -1 se der erro.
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

// Escreve nbytes a partir do cursor. Retorna quantos bytes escreveu
// ou -1 se der erro.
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

	// Arquivo novo ja nasce com 1 bloco reservado (ver myFSOpen),
	// entao mesmo com tamanho 0 ele pode ter o bloco 0.
	if (fileBlocks == 0 && inodeGetBlockAddr(inode, 0) != 0) fileBlocks = 1;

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

			// Grava primeiro. Se falhar, devolve o bloco ao bitmap.
			if (writeBlock(d, lba, block) != 0) {
				freeBlock(d, lba);
				break;
			}

			// Liga o bloco ao i-node. O appendBlock usa o inodeAddBlock do
			// professor, mas antes protege arquivos vazios antigos do erro
			// do inodeFindFreeInode.
			if (appendBlock(d, inode, blockNum, lba) != 0) {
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

// Fecha o arquivo: libera a posicao do descritor na tabela.
// Retorna 0 se ok ou -1 se o descritor for invalido.
int myFSClose (int fd) {
	// Nao ha nada para salvar: o myFSWrite ja grava tudo na hora.
	return releaseFD(fd, FILETYPE_REGULAR);
}

// Operações riscadas no enunciado. A VFS ainda espera essas funções na tabela.
int myFSOpenDir (Disk *d, const char *path) {
	return -1;
}

int myFSReadDir (int fd, char *filename, unsigned int *inumber) {
	return -1;
}

int myFSLink (int fd, const char *filename, unsigned int inumber) {
	return -1;
}

int myFSUnlink (int fd, const char *filename) {
	return -1;
}

int myFSCloseDir (int fd) {
	return -1;
}

// Registra as operações do MyFS com o ID 1. A VFS retorna 0 em caso de sucesso e -1 em caso de falha.
int installMyFS (void) {
    // A tabela é estática porque a VFS guarda seu endereço durante a execução.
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
