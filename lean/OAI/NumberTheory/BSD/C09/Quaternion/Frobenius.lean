module
public import Mathlib.Analysis.Matrix.Normed

/-!
## Frobenius inner product

For matrices whose entries have inner products, provide the entrywise-sum inner
product instance. Scoped in `Matrix.Norms.Frobenius` along with Mathlib's
Frobenius norm instance. Also extend the submultiplicativity lemma beyond
`RCLike` (e.g., to quaternions).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {E : Type*}
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

section
variable [SeminormedAddCommGroup E]

theorem frobenius_norm_sq (A : Matrix m n E) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_apply_le_frobenius (A : Matrix m n E) (i : m) (j : n) :
    ‖A i j‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

variable [InnerProductSpace ℝ E]

namespace Norms.Frobenius

scoped instance : InnerProductSpace ℝ (Matrix m n E) where
  inner A B := ∑ i, ∑ j, inner ℝ (A i j) (B i j)
  norm_sq_eq_re_inner A := by
    simp [frobenius_norm_sq]
  conj_inner_symm A B := by
    simp_rw [map_sum, inner_conj_symm]
  add_left A B C := by
    simp only [Matrix.add_apply, inner_add_left, Finset.sum_add_distrib]
  smul_left A B c := by
    simp only [Matrix.smul_apply, inner_smul_left, Finset.mul_sum]

end Norms.Frobenius

theorem frobenius_inner (A B : Matrix m n E) :
    inner ℝ A B = ∑ i, ∑ j, inner ℝ (A i j) (B i j) :=
  rfl

end

theorem frobenius_norm_mul_le [SeminormedRing E] (A : Matrix l m E) (B : Matrix m n E) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, frobenius_norm_sq, frobenius_norm_sq, frobenius_norm_sq]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => ‖A i k‖) (fun k => ‖B k j‖))
  rw [mul_apply, sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_mul_le _ _)

end Matrix
