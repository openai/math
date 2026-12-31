module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Rectangular operators on n columns

Convention for block registers in Paper 9.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Matrix
open scoped Kronecker

variable {α β γ R : Type} (n : ℕ) [CommSemiring R]

/-- Apply the same operator on each of n columns. -/
def blowUp (A : Matrix α β R) : Matrix (α × Fin n) (β × Fin n) R :=
  A ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)

theorem blowUp_apply (A : Matrix α β R) (i j k l) :
    blowUp n A (i,j) (k,l) = if j = l then A i k else 0 := by
  simp [blowUp, one_apply]

@[simp] theorem blowUp_zero : blowUp n (0 : Matrix α β R) = 0 :=
  zero_kronecker _

@[simp] theorem blowUp_add (A B : Matrix α β R) : blowUp n (A + B) = blowUp n A + blowUp n B :=
  add_kronecker A B _

@[simp] theorem blowUp_one [DecidableEq α] : blowUp n (1 : Matrix α α R) = 1 :=
  one_kronecker_one

theorem blowUp_mul [Fintype β] (A : Matrix α β R) (B : Matrix β γ R) :
    blowUp n (A * B) = blowUp n A * blowUp n B := by
  simp only [blowUp, ← mul_kronecker_mul, Matrix.one_mul]

theorem blowUp_smul {S : Type*} [SMul S R] [IsScalarTower S R R] (s : S)
    (A : Matrix α β R) : blowUp n (s • A) = s • blowUp n A := smul_kronecker s A _


theorem blowUp_mulVec [Fintype β] (A : Matrix α β R) (x : β × Fin n → R) (i j) :
    (blowUp n A *ᵥ x) (i,j) = (A *ᵥ fun l => x (l,j)) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blowUp_apply]

theorem blowUp_conjTranspose [StarRing R] (A : Matrix α β R) :
    blowUp n Aᴴ = (blowUp n A)ᴴ := by
  simp only [blowUp, conjTranspose_kronecker, conjTranspose_one]

theorem map_blowUp {S : Type} [CommSemiring S] {A : Matrix α β R} (f : R →+* S) :
    (blowUp n A).map f = blowUp n (A.map f) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [blowUp_apply, apply_ite f]

theorem submatrix_blowUp {δ : Type} (A : Matrix α β R) (f : γ → α) (g : δ → β) :
    (blowUp n A).submatrix (Prod.map f id) (Prod.map g id) =
      blowUp n (A.submatrix f g) := rfl

end OAI.NumberTheory.Langlands.BlochKato
