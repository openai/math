module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.Analysis.MatrixNorm.InversePair

/-!
# Squared Frobenius norm of square matrices

The squared norm is the sum of squared entry norms and the trace of the
matrix times its conjugate transpose. It is preserved by reindexing and
unitary changes of basis and is additive over diagonal blocks.
-/

public noncomputable section

namespace OAI.LinearAlgebra

open Matrix OAI.Analysis.MatrixNorm
open scoped Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Squared Frobenius norm. -/
@[expose] def frobeniusNormSq (A : Matrix ι ι ℂ) : ℝ := ‖A‖^2

lemma frobeniusNormSq_nonneg (A : Matrix ι ι ℂ) : 0 ≤ frobeniusNormSq A := sq_nonneg _

lemma frobeniusNormSq_zero : frobeniusNormSq (0 : Matrix ι ι ℂ) = 0 := by simp [frobeniusNormSq]

lemma frobeniusNormSq_entries (A : Matrix ι ι ℂ) : frobeniusNormSq A = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp only [frobeniusNormSq, Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖A i j‖)

lemma frobeniusNormSq_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (e : κ ≃ ι) :
    frobeniusNormSq (A.submatrix e e) = frobeniusNormSq A := by
  rw [frobeniusNormSq_entries, frobeniusNormSq_entries]
  exact Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl

lemma frobeniusNormSq_fromBlocks_zero (A : Matrix ι ι ℂ) :
    frobeniusNormSq (fromBlocks A 0 0 (0 : Matrix ι ι ℂ)) = frobeniusNormSq A := by
  simp [frobeniusNormSq_entries,Fintype.sum_sum_type]

lemma frobeniusNormSq_trace (A : Matrix ι ι ℂ) : (frobeniusNormSq A : ℂ) = (A*Aᴴ).trace := by
  simp [trace, Matrix.mul_apply, frobeniusNormSq_entries, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma frobeniusNormSq_blockDiagonal' {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : ∀ i, Matrix (κ i) (κ i) ℂ) :
    frobeniusNormSq (blockDiagonal' A) = ∑ i, frobeniusNormSq (A i) := by
  rw [← Complex.ofReal_inj, frobeniusNormSq_trace, blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul, trace_blockDiagonal', Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (frobeniusNormSq_trace (A i)).symm

lemma frobeniusNormSq_rotate {A B U : Matrix ι ι ℂ} (h : InversePair U Uᴴ) (e : U * A = B * U) :
    frobeniusNormSq A = frobeniusNormSq B := by
  rw [← Complex.ofReal_inj, frobeniusNormSq_trace, frobeniusNormSq_trace]
  calc
    _ = (U * A * (U * A)ᴴ).trace := by
      rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_comm _ Uᴴ,
        Matrix.mul_assoc U A, ← Matrix.mul_assoc, h.left, one_mul]
    _ = _ := by
      rw [e, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B U,
        h.right, mul_one]

end OAI.LinearAlgebra
