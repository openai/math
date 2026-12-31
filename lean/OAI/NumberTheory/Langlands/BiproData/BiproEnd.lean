module

public import OAI.NumberTheory.Langlands.BiproData.BiproMatrix
public import OAI.NumberTheory.Langlands.AbelEnd
public import Mathlib.Data.Matrix.Basic

/-!
# Matrices over an endomorphism ring

`BiproData.toMatrix` and `ofMatrix` for a common scalar object.
Rectangular case follows BiproMatrix: morphisms **from** first biproduct
to second; matrices target × source.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData

open scoped Ac

variable {C : Ac} {I J K : Type*} {X : C}
variable (p : BiproData (fun _ : I => X))
variable (q : BiproData (fun _ : J => X))
variable (r : BiproData (fun _ : K => X))

def toMatrix (f : Mor p.obj q.obj) : Matrix J I (Mor X X) :=
  Matrix.of (p.entry q f)

theorem toMatrix_apply (f : Mor p.obj q.obj) (j i) :
    p.toMatrix q f j i = p.incl i ≫ₐ f ≫ₐ q.proj j := rfl

@[simp]
theorem toMatrix_zero : p.toMatrix q 0 = 0 := Matrix.ext (entry_zero p q)

@[simp]
theorem toMatrix_add (f g : Mor p.obj q.obj) :
    p.toMatrix q (f + g) = p.toMatrix q f + p.toMatrix q g :=
  Matrix.ext (entry_add p q f g)

@[simp]
theorem toMatrix_aid [DecidableEq I] : p.toMatrix p (aid _) = 1 := by
  ext j i
  rw [Matrix.one_apply]
  split
  · subst j; exact entry_aid p i
  · exact entry_aid_ne p ‹_›

theorem toMatrix_seq [Fintype J] (f : Mor p.obj q.obj) (g : Mor q.obj r.obj) :
    p.toMatrix r (f ≫ₐ g) = q.toMatrix r g * p.toMatrix q f :=
  Matrix.ext (entry_seq p q r f g)

section
variable [Finite I] [Finite J]

def ofMatrix (A : Matrix J I (Mor X X)) : Mor p.obj q.obj := p.matrix q A

@[simp]
theorem toMatrix_ofMatrix (A : Matrix J I (Mor X X)) :
    p.toMatrix q (p.ofMatrix q A) = A :=
  Matrix.ext (entry_matrix p q A)

@[simp]
theorem ofMatrix_toMatrix (f : Mor p.obj q.obj) :
    p.ofMatrix q (p.toMatrix q f) = f :=
  matrix_entry p q f

theorem toMatrix_injective : Function.Injective (p.toMatrix q) :=
  Function.LeftInverse.injective (ofMatrix_toMatrix p q)

@[simp]
theorem ofMatrix_zero : p.ofMatrix q 0 = 0 :=
  p.toMatrix_injective q (by simp)

@[simp]
theorem ofMatrix_add (A B : Matrix J I (Mor X X)) :
    p.ofMatrix q (A + B) = p.ofMatrix q A + p.ofMatrix q B :=
  p.toMatrix_injective q (by simp)

@[simp]
theorem ofMatrix_one [DecidableEq I] : p.ofMatrix p 1 = aid _ :=
  p.toMatrix_injective p (by simp)

end

theorem ofMatrix_mul [Finite I] [Fintype J] [Finite K]
    (A : Matrix K J (Mor X X)) (B : Matrix J I (Mor X X)) :
    p.ofMatrix r (A * B) = p.ofMatrix q B ≫ₐ q.ofMatrix r A :=
  p.toMatrix_injective r (by rw [toMatrix_seq p q, toMatrix_ofMatrix, toMatrix_ofMatrix,
    toMatrix_ofMatrix])

variable [Fintype I]

/-- Assemble square matrices into endomorphisms of the biproduct. -/
def ofMatrixEquiv : Matrix I I (Mor X X) ≃+* Mor p.obj p.obj where
  toFun := p.ofMatrix p
  invFun := p.toMatrix p
  left_inv := toMatrix_ofMatrix p p
  right_inv := ofMatrix_toMatrix p p
  map_mul' := ofMatrix_mul p p p
  map_add' := ofMatrix_add p p

@[simp]
theorem ofMatrixEquiv_apply (A) : p.ofMatrixEquiv A = p.ofMatrix p A := rfl

@[simp]
theorem ofMatrixEquiv_symm_apply (f) :
    p.ofMatrixEquiv.symm f = p.toMatrix p f := rfl

end OAI.NumberTheory.Langlands.BiproData
