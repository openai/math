module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chart naturality on tensor densities

For the Einstein Euler expression of Ma2.1, Killing operator and density diversion,
we state the local change-of-chart identities in the packed conventions of
`EAlg`. No slicing or orientation hypothesis. We also give fiber algebra
for `weigh`, the contravariant density change (volume Jacobian included).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Matrix WJ
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

/-- On dual packed coordinates of symmetric contravariant densities. -/
def weigh (S : M) : N := |S.det| • (pullMat S⁻¹)ᵀ

theorem weigh_one : weigh 1 = 1 := by simp [weigh, pullMat_one]

theorem weigh_mul (S T : M) : weigh (S * T) = weigh T * weigh S := by
  unfold weigh
  rw [det_mul, abs_mul, Matrix.mul_inv_rev, pullMat_mul, transpose_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]

variable {S : M}

theorem weigh_det (hS : S.det ≠ 0) : (weigh S).det ≠ 0 :=
  det_ne_zero_of_left_inverse (show weigh S⁻¹ * weigh S = 1 from by
    rw [← weigh_mul, mul_inv_mat hS, weigh_one])

theorem weigh_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {n : ℕ∞ω} {f : E → M}
    (hf : ContDiffAt ℝ n f x) (hd : (f x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => weigh (f y)) x := by
  unfold weigh
  simp only [← Real.sqrt_sq_eq_abs]
  exact ((hf.matrix_det.pow 2).sqrt (pow_ne_zero _ hd)).smul
    (pullMat_cd (hf.matrix_inv hd)).matrix_transpose

/-- Density pairing cancellation. -/
theorem weigh_dot_pullMat (hS : S.det ≠ 0) (t h : G) :
    (weigh S *ᵥ t) ⬝ᵥ (pullMat S *ᵥ h) = |S.det| * (t ⬝ᵥ h) := by
  rw [weigh, smul_mulVec, smul_dotProduct, mv_dot, transpose_transpose, mulVec_mulVec,
    ← pullMat_mul, mul_inv_mat hS, pullMat_one, one_mulVec, smul_eq_mul]

private theorem pair_dual (A : M) (h : G) :
    dualTen A ⬝ᵥ h = trace (A * mat h) := by
  rw [dualTen_dot, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [mat_apply, ix_swap]

theorem transpose_pullMat_dualTen (S A : M) :
    (pullMat S)ᵀ *ᵥ dualTen A = dualTen (S * A * Sᵀ) := by
  refine ext_dot fun h => ?_
  rw [mv_dot, transpose_transpose, pair_dual, pair_dual, mat_pullMat,
    ← mul_assoc, trace_mul_comm _ S]
  simp only [mul_assoc]

theorem dualMat_transpose_pullMat (S : M) (t : G) :
    dualMat ((pullMat S)ᵀ *ᵥ t) = S * dualMat t * Sᵀ := by
  nth_rw 1 [← dualTen_dualMat t]
  rw [transpose_pullMat_dualTen, dualMat_dualTen_of_isSymm]
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_dualMat t).eq, mul_assoc]

theorem dualMat_weigh (S : M) (t : G) :
    dualMat (weigh S *ᵥ t) = |S.det| • (S⁻¹ * dualMat t * S⁻¹ᵀ) := by
  rw [weigh, smul_mulVec, map_smul, dualMat_transpose_pullMat]

theorem det_mat_pullMat (S : M) (g : G) :
    (mat (pullMat S *ᵥ g)).det = S.det ^ 2 * (mat g).det := by
  rw [mat_pullMat, det_mul, det_mul, det_transpose, sq, mul_right_comm]

theorem det_ne_mat_pullMat (hS : S.det ≠ 0) {g : G} (hg : (mat g).det ≠ 0) :
    (mat (pullMat S *ᵥ g)).det ≠ 0 := by
  rw [det_mat_pullMat]
  exact mul_ne_zero (pow_ne_zero _ hS) hg

theorem dvol_pullMat (S : M) (g : G) :
    dvol (pullMat S *ᵥ g) = |S.det| * dvol g := by
  rw [dvol, dvol, det_mat_pullMat, abs_mul, abs_of_nonneg (sq_nonneg S.det),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem inv_mat_pullMat (S : M) (g : G) :
    (mat (pullMat S *ᵥ g))⁻¹ = S⁻¹ * (mat g)⁻¹ * S⁻¹ᵀ := by
  rw [mat_pullMat, Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv, mul_assoc]

theorem inv_mat_pullMat_transpose (hS : S.det ≠ 0) (g : G) :
    (mat (pullMat S *ᵥ g))⁻¹ * Sᵀ = S⁻¹ * (mat g)⁻¹ := by
  rw [inv_mat_pullMat, mul_assoc, ← transpose_mul, mul_inv_mat hS, transpose_one, mul_one]

theorem mul_inv_mat_pullMat (hS : S.det ≠ 0) (g : G) :
    S * (mat (pullMat S *ᵥ g))⁻¹ = (mat g)⁻¹ * S⁻¹ᵀ := by
  rw [inv_mat_pullMat, ← mul_assoc, ← mul_assoc, mul_inv_mat hS, one_mul]

theorem tr_pullMat (hS : S.det ≠ 0) (g h : G) :
    tr (pullMat S *ᵥ g) (pullMat S *ᵥ h) = tr g h := by
  rw [tr_trace, tr_trace, mat_pullMat S h, ← mul_assoc, ← mul_assoc,
    inv_mat_pullMat_transpose hS, trace_mul_comm _ S, ← mul_assoc,
    ← mul_assoc, mul_inv_mat hS, one_mul]

theorem rev_pullMat (hS : S.det ≠ 0) (g h : G) :
    rev (pullMat S *ᵥ g) (pullMat S *ᵥ h) = pullMat S *ᵥ rev g h := by
  rw [rev, rev, tr_pullMat hS, mulVec_sub, mulVec_smul]

theorem raise_pullMat (hS : S.det ≠ 0) (g h : G) :
    raise (pullMat S *ᵥ g) *ᵥ pullMat S *ᵥ h = weigh S *ᵥ raise g *ᵥ h := by
  apply dualMat_injective
  rw [dualMat_raise, dvol_pullMat, dualMat_weigh, dualMat_raise,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mat_pullMat S h,
    ← mul_assoc, ← mul_assoc, inv_mat_pullMat_transpose hS, mul_assoc _ S,
    mul_inv_mat_pullMat hS]
  simp only [mul_assoc]

theorem dens_pullMat (S : M) (g : G) :
    dens (pullMat S *ᵥ g) = weigh S *ᵥ dens g := by
  rw [dens, dens, dvol_pullMat, inv_mat_pullMat, weigh,
    smul_mulVec, mulVec_smul, smul_smul, transpose_pullMat_dualTen]

theorem dewitt_pullMat (hS : S.det ≠ 0) (g h : G) :
    dewitt (pullMat S *ᵥ g) *ᵥ pullMat S *ᵥ h = weigh S *ᵥ dewitt g *ᵥ h := by
  rw [dewitt_mulVec, dewitt_mulVec, rev_pullMat hS, raise_pullMat hS, mulVec_smul]

/-! ## Naturality -/

class CovarianceAPI : Prop where
  /-- `v` is a covector field. -/
  killing_pullMat {φ : X → X} {x : X} {g : X → G} {v : X → X}
    (hφ : ContDiffAt ℝ 2 φ x) (hj : (jacmat φ x).det ≠ 0)
    (hg : ContDiffAt ℝ 1 g (φ x)) (hd : (mat (g (φ x))).det ≠ 0)
    (hv : ContDiffAt ℝ 1 v (φ x)) :
    killing (j1 (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) x)
        (j1 (fun y => (jacmat φ y)ᵀ *ᵥ v (φ y)) x) =
      pullMat (jacmat φ x) *ᵥ killing (j1 g (φ x)) (j1 v (φ x))
  /-- Divergence of a tensor density transforms as a vector density. -/
  dvg_pullMat {φ : X → X} {x : X} {g t : X → G}
    (hφ : ContDiffAt ℝ 2 φ x) (hj : (jacmat φ x).det ≠ 0)
    (hg : ContDiffAt ℝ 1 g (φ x)) (hd : (mat (g (φ x))).det ≠ 0)
    (ht : ContDiffAt ℝ 1 t (φ x)) :
    dvg (j1 (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) x)
        (j1 (fun y => weigh (jacmat φ y) *ᵥ t (φ y)) x) =
      |(jacmat φ x).det| • ((jacmat φ x)⁻¹ *ᵥ dvg (j1 g (φ x)) (j1 t (φ x)))
  /-- The Euler operator gives a symmetric tensor density. -/
  ein_pullMat {φ : X → X} {x : X} {g : X → G}
    (hφ : ContDiffAt ℝ 3 φ x) (hj : (jacmat φ x).det ≠ 0)
    (hg : ContDiffAt ℝ 2 g (φ x)) (hd : (mat (g (φ x))).det ≠ 0)
    (Λ : ℝ) :
    ein Λ (j2 (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) x) =
      weigh (jacmat φ x) *ᵥ ein Λ (j2 g (φ x))

export CovarianceAPI (killing_pullMat dvg_pullMat ein_pullMat)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg
