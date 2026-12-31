module

public import OAI.NumberTheory.Langlands.Fock.Detect

/-!
# Tracking objects up to isomorphism

Logical relation for two layers of product computation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

section

variable {I : Type} {P : I → Ac.{0}} {C : Ac.{0}} (J : ∀ i, AF (P i) C)

/-- Family of atoms, and its internal arrows. -/
def cells (x : (i : I) × (P i)) : C := J x.1 x.2

inductive Cell : ∀ {x y}, Mor (cells J x) (cells J y) → Prop
  | mk {i} {x y} (f : Mor x y) :
    Cell (x := ⟨i, x⟩) (y := ⟨i, y⟩) ((J i).map f)

end

variable {A B C D E F : Ac}

structure Token (J : AF A D) (x : A) (X : D) where
  via : IsoA X (J x)

namespace Token

variable {J : AF A D} {x x' x'' : A} {X X' X'' : D}

def plain (J : AF A D) (x : A) : Token J x (J x) :=
  ⟨.refl _⟩

def Maps (i : Token J x X) (i' : Token J x' X') (a : Mor X X') (f : Mor x x') : Prop :=
  a ≫ₐ i'.via.hom = i.via.hom ≫ₐ J.map f

lemma id (i : Token J x X) : i.Maps i (aid _) (aid _) := by
  unfold Maps; simp

lemma basic (J : AF A D) (f : Mor x x') :
    (plain J x).Maps (plain J x') (J.map f) f := by simp [Maps, plain]

lemma compare (i : Token J x X) : i.Maps (plain J x) i.via.hom (aid x) := by
  simp [Maps, plain]

lemma exists_lift (i : Token J x X) (i' : Token J x' X') (e : IsoA x x') :
    ∃ E : IsoA X X', i.Maps i' E.hom e.hom :=
  ⟨i.via.trans ((J.iso e).trans i'.via.symm), by unfold Maps; simp [AF.iso]⟩

variable {i : Token J x X} {i' : Token J x' X'} {i'' : Token J x'' X''}
    {a : Mor X X'} {f : Mor x x'}

lemma Maps.seq {b : Mor X' X''} {g : Mor x' x''} (h : i.Maps i' a f) (k : i'.Maps i'' b g) :
    i.Maps i'' (a ≫ₐ b) (f ≫ₐ g) := by
  unfold Maps at *
  rw [Mor.seq_assoc, k, ← Mor.seq_assoc, h, Mor.seq_assoc, J.map_seq]

lemma Maps.ext {a' f'} (h : i.Maps i' a f) (k : i.Maps i' a' f') (e : f = f') :
    a = a' := by
  subst f'
  exact i'.via.hom_isIso.cancel_right.mp (h.trans k.symm)

lemma Maps.back {U U' : D} {j : Token J x U} {j' : Token J x' U'}
    {u : Mor X U} {v : Mor X' U'} {b : Mor U U'}
    (h : j.Maps j' b f) (l : i.Maps j u (aid _)) (r : i'.Maps j' v (aid _))
    (e : u ≫ₐ b = a ≫ₐ v) :
    i.Maps i' a f := by
  unfold Maps at *
  rw [J.map_aid, Mor.seq_aid] at l r
  rw [← l, ← r, ← Mor.seq_assoc, ← e, Mor.seq_assoc, h, Mor.seq_assoc]

variable {m : BiAF A B C} {n : BiAF D E F} {K : AF B E} {L : AF C F}
    {y y' : B} {Y Y' : E} {j : Token K y Y} {j' : Token K y' Y'}
    (mul : BiAI (n.pre J K) (m.post L))

def prod (i : Token J x X) (j : Token K y Y) : Token L (m x y) (n X Y) :=
  ⟨(n.iso i.via j.via).trans (mul.app x y)⟩

lemma Maps.prod {b g} (h : i.Maps i' a f) (k : j.Maps j' b g) :
    (Token.prod mul i j).Maps (Token.prod mul i' j') (n.map a b) (m.map f g) := by
  unfold Maps at *
  change n.map a b ≫ₐ n.map _ _ ≫ₐ (mul.app x' y').hom =
    (n.map _ _ ≫ₐ (mul.app x y).hom) ≫ₐ _
  rw [← Mor.seq_assoc, ← n.map_seq, h, k, n.map_seq, Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  exact mul.natural f g

lemma Maps.prod_id {U : D} {V : E} {i' : Token J x U} {j' : Token K y V} {a b}
    (h : i.Maps i' a (aid _)) (k : j.Maps j' b (aid _)) :
    (Token.prod mul i j).Maps (Token.prod mul i' j') (n.map a b) (aid _) := by
  have e := h.prod mul k
  rw [m.map_aid] at e
  exact e

end Token

end OAI.NumberTheory.Langlands.Fock
