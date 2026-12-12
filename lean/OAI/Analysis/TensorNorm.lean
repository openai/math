module

public import OAI.Analysis.MatrixNorm
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-! # Multiplicativity of the operator norm for Kronecker products -/

public section

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open WithLp
open Matrix

namespace OAI.Analysis.TensorNorm

variable {K m n p q : Type*} [RCLike K]
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

variable [DecidableEq n] [DecidableEq q]

open OAI.NumberTheory.Transcendence.Groups

lemma norm_toLp_vecTensor (x : m → K) (y : p → K) :
    ‖toLp 2 (vecTensor x y)‖ = ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp [vecTensor, mul_pow, Finset.mul_sum]

lemma l2_opNorm_kronecker (A : Matrix m n K) (B : Matrix p q K) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  refine le_antisymm (l2_opNorm_kronecker_le A B) ?_
  refine l2_opNorm_mul_le (norm_nonneg _) fun x => ?_
  rw [mul_comm]
  refine l2_opNorm_mul_le (by positivity) fun y => ?_
  rw [mul_comm, ← norm_toLp_vecTensor, ← kronecker_mulVec_vecTensor, mul_assoc,
    ← norm_toLp_vecTensor]
  exact (l2_opNorm_le_iff (norm_nonneg _)).mp le_rfl _

end OAI.Analysis.TensorNorm

namespace Matrix

export OAI.Analysis.TensorNorm
  (norm_toLp_vecTensor l2_opNorm_kronecker)

end Matrix
