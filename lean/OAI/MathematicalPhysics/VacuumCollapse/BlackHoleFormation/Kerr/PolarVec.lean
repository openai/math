module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Polar vector decomposition

`dpolar z t r w` is the tangent vector at `z` with time, defining-function
and angular components `t`, `r`, `w` (assuming `w` tangent to the sphere).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

/-- Vector in polar coordinates. -/
def dpolar (z : V 4) (t r : ℝ) (w : V 3) : V 4 :=
  tx t ((2 - x z) • w - r • ang z)

@[simp] lemma dpolar_time (z : V 4) (t r : ℝ) (w : V 3) : dpolar z t r w 0 = t := rfl

lemma sp_dpolar (z : V 4) (t r : ℝ) (w : V 3) :
    sp (dpolar z t r w) = (2 - x z) • w - r • ang z :=
  sp_tx _ _

variable {z : V 4} {w : V 3}

lemma fderiv_x_dpolar (hz : x z < 2) (hw : ang z ⬝ᵥ w = 0) (t r : ℝ) :
    fderiv ℝ x z (dpolar z t r w) = r := by
  rw [fderiv_x hz, sp_dpolar, dotProduct_sub, dotProduct_smul, dotProduct_smul, hw,
    smul_zero, ang_dot hz, smul_eq_mul, mul_one, zero_sub, neg_neg]

lemma fderiv_ang_dpolar (hz : x z < 2) (hw : ang z ⬝ᵥ w = 0) (t r : ℝ) :
    fderiv ℝ ang z (dpolar z t r w) = w := by
  have e := fderiv_x_dpolar hz hw t r
  rw [fderiv_x hz, neg_eq_iff_eq_neg] at e
  rw [fderiv_ang hz, e, sp_dpolar, neg_smul, sub_neg_eq_add, sub_add_cancel,
    inv_smul_smul₀ (sub_pos.mpr hz).ne']

lemma ang_dot_fderiv (hz : x z < 2) (v : V 4) :
    ang z ⬝ᵥ fderiv ℝ ang z v = 0 := by
  rw [fderiv_ang hz, dotProduct_smul, dotProduct_sub, dotProduct_smul, ang_dot hz,
    smul_eq_mul _ (1 : ℝ), mul_one, sub_self, smul_zero]

lemma dpolar_repr (hz : x z < 2) (v : V 4) :
    dpolar z (v 0) (fderiv ℝ x z v) (fderiv ℝ ang z v) = v := by
  rw [dpolar, fderiv_x hz, fderiv_ang hz, smul_inv_smul₀ (sub_pos.mpr hz).ne',
    neg_smul, sub_neg_eq_add, sub_add_cancel, tx_sp]

lemma polar_ext {u v : V 4} (hz : x z < 2) (ht : u 0 = v 0)
    (hx : fderiv ℝ x z u = fderiv ℝ x z v)
    (hn : fderiv ℝ ang z u = fderiv ℝ ang z v) : u = v := by
  rw [← dpolar_repr hz u, ht, hx, hn, dpolar_repr hz]

lemma hasDerivAt_polar {t r : ℝ → ℝ} {n : ℝ → V 3} {t' r' : ℝ} {n' : V 3} {s : ℝ}
    (ht : HasDerivAt t t' s) (hr : HasDerivAt r r' s) (hn : HasDerivAt n n' s)
    (hr₂ : r s < 2) (hn₁ : rad (n s) = 1) :
    HasDerivAt (fun s => polar (t s) (r s) (n s))
      (dpolar (polar (t s) (r s) (n s)) t' r' n') s := by
  rw [dpolar, x_polar _ hr₂ hn₁, ang_polar _ hr₂ hn₁,
    sub_eq_add_neg ((2 - r s) • n'), ← neg_smul]
  exact ht.tx ((hr.const_sub 2).smul hn)

open scoped _root_.ContDiff

lemma contDiffAt_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {t r : E → ℝ} {n : E → V 3} {s : E}
    (ht : ContDiffAt ℝ k t s) (hr : ContDiffAt ℝ k r s) (hn : ContDiffAt ℝ k n s) :
    ContDiffAt ℝ k (fun s => polar (t s) (r s) (n s)) s :=
  ht.tx ((contDiffAt_const.sub hr).smul hn)

/-- Covector `dx`. -/
def covX (z : V 4) : V 4 := fun i => pd i x z

lemma covX_dot (z v : V 4) : covX z ⬝ᵥ v = fderiv ℝ x z v := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
  rfl

lemma covX_eq (hz : x z < 2) : covX z = tx 0 (-ang z) := by
  funext i
  induction i using Fin.cases with
  | zero => exact pd_zero_x hz
  | succ i =>
    rw [tx_succ]
    exact pd_succ_x hz i

lemma contDiffAt_covX {k : ℕ∞ω} (hz : x z < 2) : ContDiffAt ℝ k covX z :=
  (contDiffAt_const.tx (contDiffAt_ang hz).neg).congr_of_eventuallyEq
    ((continuous_x.continuousAt.eventually_lt continuousAt_const hz).mono fun _ h => covX_eq h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
