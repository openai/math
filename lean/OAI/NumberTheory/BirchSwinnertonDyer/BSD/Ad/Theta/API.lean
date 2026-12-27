module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Factor

/-!
# Double theta gate main estimates

`Laws` states the estimates and `laws` packages their proofs. The proof reduces
nonvanishing by modular covariance, then uses cusp and row estimates to obtain
uniform bounds on compact sets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

/-- Laws of the double theta gate. -/
theorem laws : Laws := by
  exact laws_impl

theorem N_nonneg (τ v) : 0 ≤ N τ v := by
  unfold N
  positivity

theorem N_pos {τ v} (h : 0 < dlat v) : 0 < N τ v := by
  unfold N
  exact inv_pos.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr (laws.theta_ne h)))

theorem isUnit_M {τ v w} (hv : 0 < dlat v) (hw : 0 < dlat ((2:ℝ) • w)) :
    IsUnit (M τ v w) := by
  rw [isUnit_iff_isUnit_det, laws.addition, isUnit_iff_ne_zero, neg_ne_zero]
  exact mul_ne_zero (laws.theta_ne hv) (laws.theta_ne hw)

theorem isUnit_J {τ z w} (hz : 0 < dlat ((ell τ).symm z)) (hw : 0 < dlat ((2:ℝ) • w)) :
    IsUnit (J τ z w) := by
  rw [J, Algebra.smul_def]
  refine IsUnit.mul (IsUnit.map _ (isUnit_iff_ne_zero.mpr ?_)) (isUnit_M hz hw)
  exact_mod_cast (N_pos (τ := τ) hz).ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
