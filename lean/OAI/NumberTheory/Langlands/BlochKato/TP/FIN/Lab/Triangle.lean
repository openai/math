module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Play
public import Mathlib.Data.Matrix.Block

/-!
# Block triangular matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


variable {R S V : Type*} {ι κ : Type*} [CommRing R] [CommRing S]

structure Tri (A : Matrix ι ι R) (B : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Prop where
  top : ∀ i j, B (.inl i) (.inl j) = A i j
  zero : ∀ i j, B (.inr i) (.inl j) = 0

variable {A C : Matrix ι ι R} {B D : Matrix (ι ⊕ κ) (ι ⊕ κ) R}

lemma Tri.block {P Q} : Tri A (Matrix.fromBlocks A (P : Matrix ι κ R) 0 Q) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

lemma Tri.map (h : Tri A B) (f : R →+* S) :
    Tri (A.map f) (B.map f) :=
  ⟨fun i j => congrArg f (h.top i j),fun i j => by rw [Matrix.map_apply,h.zero,map_zero]⟩

lemma Tri.smul (h : Tri A B) (r : R) : Tri (r • A) (r • B) :=
  ⟨fun i j => congrArg (r * ·) (h.top i j),fun _ _ => by rw [Matrix.smul_apply,h.zero,smul_zero]⟩

lemma Tri.mul [Fintype ι] [Fintype κ] (h : Tri A B) (g : Tri C D) :
    Tri (A * C) (B * D) := by
  constructor <;> intro i j <;>
    simp [Matrix.mul_apply,Fintype.sum_sum_type,h.top,h.zero,g.top,g.zero]

variable [AddCommGroup V]

def pad : (ι → V) →+ (ι ⊕ κ → V) where
  toFun x := Sum.elim x 0
  map_zero' := funext (by rintro (_|_) <;> rfl)
  map_add' _ _ := funext (by rintro (_|_); rfl; exact (add_zero 0).symm)

@[simp] lemma pad_left (x : ι → V) (i) : pad (κ:=κ) x (.inl i) = x i := rfl
@[simp] lemma pad_right (x : ι → V) (i : κ) : pad x (.inr i) = 0 := rfl

lemma pad_inj : Function.Injective (pad (V:=V) (ι:=ι) (κ:=κ)) :=
  fun _ _ e => funext fun i => congrFun e (.inl i)

lemma pad_col {W : Type*} [AddCommGroup W] (f : V →+ W) (x : ι → V) :
    pad (κ:=κ) (col f x) = col f (pad x) :=
  funext (by rintro (_|_); rfl; exact f.map_zero.symm)

lemma Tri.pad_mv [Fintype ι] [Fintype κ] (h : Tri A B) (a : Act R V) (x) :
    pad (mv a A x) = mv a B (pad x) := by
  funext i
  cases i <;> simp [mv_apply,Fintype.sum_sum_type,h.top,h.zero,act_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
