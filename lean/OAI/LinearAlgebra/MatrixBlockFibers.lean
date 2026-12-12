module

public import OAI.Analysis.MatrixNorm.InversePair

/-!
# Matrix blocks on the fibers of a grading

A matrix supported on pairs of equal degree becomes block diagonal after
reindexing by the fibers. A unitary block diagonal matrix has unitary blocks.
-/

public section

namespace OAI.LinearAlgebra

open Matrix OAI.Analysis.MatrixNorm

/-- Reindex a matrix supported on the fibers to its block diagonal form. -/
lemma submatrix_sigmaFiberEquiv_eq_blockDiagonal {ι κ R : Type*} [Zero R] [DecidableEq κ]
    (A : Matrix ι ι R) (f : ι → κ) (h : ∀ i j, f i ≠ f j → A i j = 0) :
    A.submatrix (Equiv.sigmaFiberEquiv f) (Equiv.sigmaFiberEquiv f) =
      Matrix.blockDiagonal' (fun j => A.submatrix (Subtype.val : {i // f i = j} → ι) Subtype.val) := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  change A i i' = _
  by_cases hj : j = j'
  · subst j'
    rw [blockDiagonal'_apply_eq, submatrix_apply]
  rw [blockDiagonal'_apply_ne _ _ _ hj, h i i']
  rwa [i.property, i'.property]

/-- Each diagonal block of a unitary block diagonal matrix is unitary. -/
lemma inversePair_conjTranspose_of_blockDiagonal' {ι : Type*} [DecidableEq ι] [Fintype ι] {κ : ι → Type*}
    [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)]
    {A : ∀ i, Matrix (κ i) (κ i) ℂ}
    (h : InversePair (blockDiagonal' A) (blockDiagonal' A)ᴴ)
    (i : ι) : InversePair (A i) (A i)ᴴ := by
  have eq := h.right
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one,
    blockDiagonal'_inj] at eq
  exact InversePair.of_right (congrFun eq i)

end OAI.LinearAlgebra
