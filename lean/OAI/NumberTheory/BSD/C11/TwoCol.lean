module

public import Mathlib.Data.Matrix.Mul

@[expose] public section
namespace OAI.NumberTheory.BSD.C11
open Matrix

variable {ι : Type*}

/-- Matrix with a row block `ε j • 1` at each `j`. -/
def twoCol (ε : ι → ℤ) : Matrix (ι × Fin 2) (Fin 2) ℤ :=
  .of fun r c => if r.2 = c then ε r.1 else 0

variable (ε : ι → ℤ)

lemma twoCol_apply (r c) : twoCol ε r c = if r.2 = c then ε r.1 else 0 := rfl

lemma twoCol_mulVec (x : Fin 2 → ℤ) (r) :
    (twoCol ε *ᵥ x) r = ε r.1 * x r.2 := by
  simp [mulVec,dotProduct,twoCol_apply,ite_mul]

lemma transpose_twoCol_mulVec [Fintype ι] (x : ι × Fin 2 → ℤ) (k) :
    ((twoCol ε)ᵀ *ᵥ x) k = ∑ j, ε j * x (j,k) := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,twoCol_apply,ite_mul]

end OAI.NumberTheory.BSD.C11
