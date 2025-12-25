from __future__ import annotations
from dataclasses import dataclass, field
from collections import deque
from typing import Optional, List, Dict, Callable
import random, string, time

# ============================================================
# DM Arbres & Complexité (Partie III)
# Représentation chaînée d'un arbre n-aire (n=4)
# Opérations: construction, parcours, hauteur, recherche, chemin,
# insertion, modification, suppression, sous-arbre, complet,
# sous-arbre complet maximal, extraction, n-aire->binaire,
# + menu + évaluation expérimentale.
# PS (DM): après chaque opération => afficher l'arbre. [file:2]
# ============================================================

N_DEG = 4
MAX_LEN = 20


def rand_word(max_len: int = MAX_LEN) -> str:
    L = random.randint(1, max_len)
    return "".join(random.choice(string.ascii_lowercase) for _ in range(L))


def tmean(fn: Callable[[], object], rep: int = 5) -> float:
    t0 = time.perf_counter()
    for _ in range(rep):
        fn()
    return (time.perf_counter() - t0) / rep


@dataclass
class Node:
    info: str
    parent: Optional["Node"] = None
    children: List["Node"] = field(default_factory=list)

    def addr(self) -> int: return id(self)
    def deg(self) -> int: return len(self.children)


@dataclass
class NAryTree:
    n: int = N_DEG
    root: Optional[Node] = None

    # -------- Construction (tests) --------
    def constArbre1(self) -> None:
        self.root = Node("C:")
        u = self.ins(self.root, "Users"); p = self.ins(self.root, "ProgramFiles"); w = self.ins(self.root, "Windows")
        for x in ("Alice", "Bob", "Public"): self.ins(u, x)
        for x in ("Python", "Google", "Microsoft"): self.ins(p, x)
        s = self.ins(w, "System32"); self.ins(w, "Temp"); self.ins(s, "drivers"); self.ins(s, "config")

    def constArbre2(self) -> None:
        self.root = Node("R")
        a = self.ins(self.root, "A"); b = self.ins(self.root, "B"); c = self.ins(self.root, "C")
        a1 = self.ins(a, "A1"); a2 = self.ins(a, "A2"); self.ins(a2, "A21"); self.ins(b, "B1"); self.ins(c, "C1"); self.ins(a1, "A11")

    def build_words(self, nb: int, seed: Optional[int] = None) -> None:
        # Construction d'un arbre n-aire de mots (len<=20), n=4. [file:2]
        if seed is not None: random.seed(seed)
        if nb <= 0: self.root = None; return
        self.root = Node(rand_word())
        cand = [self.root]; created = 1
        while created < nb and cand:
            p = random.choice(cand)
            if p.deg() >= self.n: cand.remove(p); continue
            ch = Node(rand_word(), parent=p); p.children.append(ch); cand.append(ch); created += 1

    # -------- Parcours + affichage mémoire --------
    def bfs(self, r: Optional[Node] = None) -> List[Node]:
        r = self.root if r is None else r
        if r is None: return []
        q, out = deque([r]), []
        while q:
            u = q.popleft(); out.append(u); q.extend(u.children)
        return out

    def dfs(self, r: Optional[Node] = None) -> List[Node]:
        r = self.root if r is None else r
        out: List[Node] = []
        def rec(u: Node) -> None:
            out.append(u)
            for ch in u.children: rec(ch)
        if r: rec(r)
        return out

    def show_mem(self, r: Optional[Node] = None) -> None:
        r = self.root if r is None else r
        if r is None: print("(arbre vide)"); return
        print("\n--- Représentation mémoire (BFS) ---")
        for u in self.bfs(r):
            pid = u.parent.addr() if u.parent else None
            print(f"addr={u.addr()} info={u.info!r} parent={pid} children={[c.addr() for c in u.children]}")

    # -------- Hauteur --------
    def height(self, r: Optional[Node] = None) -> int:
        r = self.root if r is None else r
        if r is None: return -1
        if not r.children: return 0
        return 1 + max(self.height(ch) for ch in r.children)

    # -------- Recherche info -> adresse --------
    def find(self, info: str, r: Optional[Node] = None) -> Optional[Node]:
        for u in self.bfs(r):
            if u.info == info: return u
        return None

    # -------- Chemin a->b (adresses/objets) --------
    def path(self, a: Node, b: Node) -> List[Node]:
        anc: Dict[int, Node] = {}
        cur = a
        while cur: anc[cur.addr()] = cur; cur = cur.parent
        path_b: List[Node] = []; cur = b; lca = None
        while cur:
            path_b.append(cur)
            if cur.addr() in anc: lca = cur; break
            cur = cur.parent
        if lca is None: return []
        path_a: List[Node] = []; cur = a
        while cur is not lca: path_a.append(cur); cur = cur.parent
        path_a.append(lca)
        return path_a + list(reversed(path_b[:-1]))

    # -------- Insertion / modification --------
    def ins(self, parent: Node, info_a: str) -> Node:
        if parent.deg() >= self.n: raise ValueError("Degré max atteint")
        ch = Node(info_a, parent=parent); parent.children.append(ch); return ch

    def mod(self, node: Node, new_info: str) -> None:
        node.info = new_info

    # -------- Suppression (2 cas) --------
    def del_subtree(self, node: Node) -> None:
        # Cas: supprimer node + son sous-arbre
        if self.root is None: return
        if node is self.root: self.root = None; return
        p = node.parent
        if p: p.children = [c for c in p.children if c is not node]
        node.parent = None

    def del_promote(self, node: Node) -> None:
        # Cas: supprimer node, remonter ses enfants vers le parent si place
        if self.root is None: return
        if node is self.root:
            if not node.children: self.root = None; return
            nr = node.children[0]; nr.parent = None
            for ch in node.children[1:]:
                if nr.deg() < self.n: ch.parent = nr; nr.children.append(ch)
            self.root = nr
            return
        p = node.parent
        if not p: return
        p.children = [c for c in p.children if c is not node]
        for ch in node.children:
            if p.deg() >= self.n: break
            ch.parent = p; p.children.append(ch)
        node.parent = None; node.children = []

    # -------- Sous-arbre (afficher + extraire) --------
    def clone(self, x: Node) -> Node:
        nr = Node(x.info)
        def rec(src: Node, dst: Node) -> None:
            for ch in src.children:
                n2 = Node(ch.info, parent=dst); dst.children.append(n2); rec(ch, n2)
        rec(x, nr); return nr

    def extract(self, x: Node) -> "NAryTree":
        t = NAryTree(n=self.n); t.root = self.clone(x); return t

    # -------- Arbre complet (n-aire) --------
    def is_complete(self, r: Optional[Node] = None) -> bool:
        r = self.root if r is None else r
        if r is None: return True
        q = deque([r]); must_leaf = False
        while q:
            u = q.popleft(); k = len(u.children)
            if must_leaf and k > 0: return False
            if k < self.n: must_leaf = True
            q.extend(u.children)
        return True

    # -------- Sous-arbre complet maximal --------
    def max_complete_root(self, R: Optional[Node] = None) -> Optional[Node]:
        R = self.root if R is None else R
        if R is None: return None
        best, best_sz = None, -1
        for u in self.bfs(R):
            if self.is_complete(u):
                sz = len(self.bfs(u))
                if sz > best_sz: best, best_sz = u, sz
        return best


# ============================================================
# Transformation n-aire -> binaire (1er fils / frère suivant)
# ============================================================
@dataclass
class BinNode:
    info: str
    left: Optional["BinNode"] = None   # premier fils
    right: Optional["BinNode"] = None  # frère suivant


def to_binary(r: Optional[Node]) -> Optional[BinNode]:
    if r is None: return None
    def conv(u: Node) -> BinNode:
        b = BinNode(u.info)
        if u.children:
            b.left = conv(u.children[0])
            cur = b.left
            for ch in u.children[1:]:
                cur.right = conv(ch); cur = cur.right
        return b
    return conv(r)


def show_bin(r: Optional[BinNode]) -> None:
    if r is None: print("(binaire vide)"); return
    q = deque([(r, 0)]); lvl = 0; line = []
    while q:
        u, l = q.popleft()
        if l != lvl: print(f"Niveau {lvl}: " + " | ".join(line)); line = []; lvl = l
        line.append(f"{u.info}({id(u)})")
        if u.left: q.append((u.left, l + 1))
        if u.right: q.append((u.right, l))
    print(f"Niveau {lvl}: " + " | ".join(line))


# ============================================================
# Évaluation expérimentale (tableau demandé)
# ============================================================
def bench() -> None:
    sizes = [10, 20, 30, 40, 50, 100, 200, 300]
    print("\nN | T(is_complete) | T(max_complete_subtree)")
    print("-" * 45)
    for N in sizes:
        T = NAryTree(n=N_DEG); T.build_words(N, seed=N)
        t1 = tmean(lambda: T.is_complete(), 5)
        t2 = tmean(lambda: T.max_complete_root(), 5)
        print(f"{N:3d} | {t1:13.6f} | {t2:21.6f}")


# ============================================================
# Menu (PS: afficher après chaque opération)
# ============================================================
def menu() -> None:
    T = NAryTree(n=N_DEG)

    def after() -> None:
        print("\n[Arbre après opération]"); T.show_mem()

    while True:
        print("\n=== MENU DM ARBRES (n=4) ===")
        print("1) constArbre1   2) constArbre2   3) aléatoire mots<=20")
        print("4) afficher mémoire   5) BFS   6) DFS   7) hauteur")
        print("8) rechercher info->adresse   9) chemin a->b")
        print("10) insertion a sous b   11) modification")
        print("12) suppression (1 sous-arbre / 2 remonter enfants)")
        print("13) afficher sous-arbre   14) vérifier complet")
        print("15) sous-arbre complet maximal   16) extraire sous-arbre")
        print("17) transformer en binaire   18) évaluation expérimentale")
        print("0) quitter")

        c = input("Choix: ").strip()

        if c == "0": break

        if c == "1":
            T.constArbre1(); after()

        elif c == "2":
            T.constArbre2(); after()

        elif c == "3":
            N = int(input("nb noeuds: ").strip())
            T.build_words(N, seed=N); after()

        elif c == "4":
            T.show_mem()

        elif c == "5":
            print([u.info for u in T.bfs()]); after()

        elif c == "6":
            print([u.info for u in T.dfs()]); after()

        elif c == "7":
            print("Hauteur =", T.height()); after()

        elif c == "8":
            x = input("info: ").strip()
            n = T.find(x)
            print("Trouvé:", (n.info, n.addr()) if n else None); after()

        elif c == "9":
            ia = input("info a: ").strip(); ib = input("info b: ").strip()
            a = T.find(ia); b = T.find(ib)
            if not a or not b: print("a ou b introuvable.")
            else: print(" -> ".join([f"{u.info}({u.addr()})" for u in T.path(a, b)]))
            after()

        elif c == "10":
            pb = input("info parent b: ").strip(); ia = input("info nouveau a: ").strip()
            p = T.find(pb)
            if not p: print("Parent introuvable.")
            else:
                try: T.ins(p, ia); print("Insertion OK.")
                except ValueError: print("Insertion impossible: degré max atteint.")
            after()

        elif c == "11":
            old = input("info a: ").strip(); new = input("new info: ").strip()
            n = T.find(old)
            if not n: print("Noeud introuvable.")
            else: T.mod(n, new); print("Modification OK.")
            after()

        elif c == "12":
            x = input("info a: ").strip()
            n = T.find(x)
            if not n: print("Noeud introuvable.")
            else:
                m = input("mode 1/2: ").strip()
                (T.del_promote if m == "2" else T.del_subtree)(n)
                print("Suppression OK.")
            after()

        elif c == "13":
            x = input("info racine a: ").strip()
            n = T.find(x)
            if not n: print("Noeud introuvable.")
            else: T.show_mem(n)
            after()

        elif c == "14":
            print("Complet ?", T.is_complete()); after()

        elif c == "15":
            r = T.max_complete_root()
            if not r: print("Arbre vide.")
            else: print("Racine sous-arbre complet maximal:", r.info, r.addr()); T.show_mem(r)
            after()

        elif c == "16":
            x = input("info racine x: ").strip()
            n = T.find(x)
            if not n: print("Noeud introuvable.")
            else:
                sub = T.extract(n)
                print("Sous-arbre extrait (copie):"); sub.show_mem()
            after()

        elif c == "17":
            broot = to_binary(T.root)
            show_bin(broot)
            after()

        elif c == "18":
            bench()

        else:
            print("Choix invalide.")


if __name__ == "__main__":
    menu()
