module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDescent

/-!
# Contravariant functor on torsion objects

`r.tor` and `r.tmap`. The basic comparison `r.markOf P` presents
the reversed torsion object via any reversed presentation; equivalently
`r.mark A B h` for a short exact sequence. These are epimorphisms (`markOf_epic`,
`mark_epic`), with naturality under maps of presentations
(`markOf_tmap`, `mark_tmap`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {X Y Z : R.C} [IsTorsion X] [IsTorsion Y] [IsTorsion Z]

def tor (X : R.C) [IsTorsion X] : S.C := r.cok (.chosen X)

instance : IsTorsion (r.tor X) := by unfold tor; infer_instance

theorem deg_tor : S.deg (r.tor X) = R.deg X := r.deg_cok _

def tmap (f : Mor X Y) : Mor (r.tor Y) (r.tor X) := r.descent.map (.chosen X) (.chosen Y) f

@[simp] theorem tmap_aid : r.tmap (aid X) = aid (r.tor X) := r.descent.map_aid _

theorem tmap_seq (f : Mor X Y) (g : Mor Y Z) :
    r.tmap (f ≫ₐ g) = r.tmap g ≫ₐ r.tmap f :=
  r.descent.map_seq _ (.chosen Y) _ f g

theorem tmap_add (f g : Mor X Y) : r.tmap (f + g) = r.tmap f + r.tmap g :=
  r.descent.map_add (.chosen X) (.chosen Y) f g

@[simp] theorem tmap_zero : r.tmap (0 : Mor X Y) = 0 :=
  add_left_cancel ((r.tmap_add (0 : Mor X Y) 0).symm.trans (by simp))

def torIso (e : IsoA X Y) : IsoA (r.tor Y) (r.tor X) :=
  ⟨r.tmap e.hom, r.tmap e.inv, by rw [← tmap_seq]; simp, by rw [← tmap_seq]; simp⟩

theorem tmap_isIso {f : Mor X Y} (h : f.IsIso) : (r.tmap f).IsIso :=
  (r.torIso h.iso).hom_isIso

variable (P : TorPres X) (Q : TorPres Y)

def markOf : Mor (r.bundle P.A).obj (r.tor X) :=
  r.proj P ≫ₐ r.descent.map (.chosen X) P (aid X)

theorem markOf_short : ShortExactA (r.map P.A P.B P.i) (r.markOf P) := by
  have hi := r.descent.vertical_isIso (.chosen X) P
  refine ⟨(r.proj_short P).monic, (ExactA.seq_mono hi.monic).mpr (r.proj_short P).exact,
    (r.proj_epic P).seq hi.epic⟩

theorem markOf_epic : (r.markOf P).Epic := (r.markOf_short P).epic

variable {P Q}

theorem markOf_tmap {a b f} (h : P.Comm Q a b f) :
    r.markOf Q ≫ₐ r.tmap f = r.map P.A Q.A a ≫ₐ r.markOf P := by
  unfold markOf tmap tor
  rw [Mor.seq_assoc, ← ContraDescent.map_seq, Mor.seq_aid,
    ← Mor.seq_assoc (r.map _ _ _), ← r.proj_descent h, Mor.seq_assoc,
    ← ContraDescent.map_seq, Mor.aid_seq]

/-- Reversed presentation. -/
@[instance_reducible]
def pres (P : TorPres X) : TorPres (r.tor X) :=
  ⟨r.bundle P.B, r.bundle P.A, _, _, r.markOf_short P, inferInstance⟩

theorem comm_pres {a b f} (h : P.Comm Q a b f) :
    (r.pres Q).Comm (r.pres P) (r.map P.B Q.B b) (r.map P.A Q.A a) (r.tmap f) :=
  ⟨show r.map _ _ Q.i ≫ₐ _ = _ ≫ₐ r.map _ _ P.i by rw [← map_seq, ← map_seq, h.left],
    r.markOf_tmap h⟩

variable (A B C D : R.Bundle)
  {i : Mor A.obj B.obj} {p : Mor B.obj X}

def mark (h : ShortExactA i p) : Mor (r.bundle A).obj (r.tor X) :=
  r.markOf ⟨A, B, i, p, h, inferInstance⟩

theorem mark_short (h : ShortExactA i p) :
    ShortExactA (r.map A B i) (r.mark A B h) :=
  r.markOf_short ⟨A, B, i, p, h, inferInstance⟩

theorem mark_epic (h : ShortExactA i p) : (r.mark A B h).Epic :=
  (r.mark_short A B h).epic

theorem mark_tmap {j : Mor C.obj D.obj} {q : Mor D.obj Y}
    (h : ShortExactA i p) (k : ShortExactA j q)
    (a : Mor A.obj C.obj) (b : Mor B.obj D.obj) (f : Mor X Y)
    (hi : i ≫ₐ b = a ≫ₐ j) (hp : p ≫ₐ f = b ≫ₐ q) :
    r.mark C D k ≫ₐ r.tmap f = r.map A C a ≫ₐ r.mark A B h :=
  r.markOf_tmap (P := ⟨A, B, i, p, h, inferInstance⟩)
    (Q := ⟨C, D, j, q, k, inferInstance⟩) ⟨hi, hp⟩

theorem isZero_tor : IsZeroA (r.tor X) ↔ IsZeroA X := by
  rw [← S.deg_eq_zero, deg_tor, R.deg_eq_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
