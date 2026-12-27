module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Hilbert-Schmidt calculations

After `open scoped Matrix.Norms.Frobenius OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HilbertSchmidt`, matrices
over ℂ are also complex inner product spaces for the Frobenius norm.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open scoped Matrix Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

lemma matrix_norm_sq_sum (A : Matrix m n ℂ) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

lemma trace_mul_conjTranspose (A : Matrix m n ℂ) :
    (A * Aᴴ).trace = ↑(‖A‖ ^ 2 : ℝ) := by
  rw [matrix_norm_sq_sum]
  simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma matrix_norm_sq (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = (A * Aᴴ).trace.re := by
  rw [trace_mul_conjTranspose, Complex.ofReal_re]

namespace HilbertSchmidt

scoped instance : InnerProductSpace ℂ (Matrix m n ℂ) where
  inner A B := (B * Aᴴ).trace
  norm_sq_eq_re_inner := matrix_norm_sq
  conj_inner_symm A B := by
    change star (A * Bᴴ).trace = (B * Aᴴ).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  add_left A B C := by
    change (C * (A + B)ᴴ).trace = (C * Aᴴ).trace + (C * Bᴴ).trace
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.trace_add]
  smul_left A B r := by
    change (B * (r • A)ᴴ).trace = star r * (B * Aᴴ).trace
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end HilbertSchmidt

open scoped HilbertSchmidt

lemma inner_matrix_complex (A B : Matrix m n ℂ) :
    inner ℂ A B = (B * Aᴴ).trace := rfl

lemma norm_trace_mul_conjTranspose_le (A B : Matrix m n ℂ) :
    ‖(B * Aᴴ).trace‖ ≤ ‖A‖ * ‖B‖ := norm_inner_le_norm (𝕜 := ℂ) A B

variable {k : Type*} [Fintype k]

lemma norm_one_sq_matrix [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ^ 2 = (Fintype.card n : ℝ) := by
  rw [matrix_norm_sq]
  simp

lemma norm_mul_of_unitary [DecidableEq n] (A : Matrix m n ℂ)
    (U : Matrix n k ℂ) (hU : U * Uᴴ = 1) : ‖A * U‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [matrix_norm_sq, matrix_norm_sq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU, Matrix.one_mul]

lemma norm_mul_of_unitary_left [DecidableEq m] (A : Matrix m n ℂ)
    (U : Matrix k m ℂ) (hU : Uᴴ * U = 1) : ‖U * A‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_mul,
      norm_mul_of_unitary, Matrix.frobenius_norm_conjTranspose]
  rw [Matrix.conjTranspose_conjTranspose]
  exact hU

lemma norm_sq_of_unitary [DecidableEq m] (A : Matrix m n ℂ) (hA : A * Aᴴ = 1) :
    ‖A‖ ^ 2 = (Fintype.card m : ℝ) := by
  rw [matrix_norm_sq, hA]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
