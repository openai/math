module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Timelike threading field

A line flow for gauge transport, radial with a repeller at x = 1/4.
Backward flow stays in any radial interval containing 1/4. Every
32 units of backward time, all trajectories return to a thin
measurement shell. Forward, trajectories away from this shell exit
through a radial boundary.

Actual metric comparison in `ThreadTime`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread

set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology

/-- Speed in `x` per unit coordinate time. -/
def speed (ρ : ℝ) : ℝ := (ρ - 1/4) / 4

/-- Radial flow coordinate. -/
def shift (s ρ : ℝ) : ℝ := 1/4 + (ρ - 1/4) * Real.exp (s / 4)

variable {r s a b ρ : ℝ} {z z' : V 4}

lemma speed_neg (h : ρ < 1/4) : speed ρ < 0 :=
  div_neg_of_neg_of_pos (sub_neg.2 h) (by norm_num)
lemma speed_pos (h : 1/4 < ρ) : 0 < speed ρ :=
  div_pos (sub_pos.2 h) (by norm_num)

lemma shift_zero (ρ : ℝ) : shift 0 ρ = ρ := by
  simp [shift]

lemma shift_shift (r s ρ : ℝ) : shift r (shift s ρ) = shift (r+s) ρ := by
  unfold shift
  rw [add_div, Real.exp_add]
  ring

lemma shift_quarter (s : ℝ) : shift s (1/4) = 1/4 := by
  simp [shift]

/-- A convex radial interval containing 1/4 is preserved backwards. -/
lemma shift_mem {I : Set ℝ} (hc : Convex ℝ I) (hq : 1/4 ∈ I) (hρ : ρ ∈ I)
    (hs : s ≤ 0) : shift s ρ ∈ I := by
  let a := Real.exp (s / 4)
  have h : a ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hs (by norm_num))
  have he : shift s ρ = (1 - a) • (1/4 : ℝ) + a • ρ := by
    simp only [smul_eq_mul, shift, a]
    ring
  rw [he]
  exact hc hq hρ (sub_nonneg.2 h) (Real.exp_pos _).le (sub_add_cancel ..)

lemma shift_lt (h : ρ < 2) (hs : s ≤ 0) : shift s ρ < 2 :=
  shift_mem (convex_Iio 2) (show 1/4 < (2:ℝ) by norm_num) h hs

lemma shift_mem_Icc (ha : a ≤ 1/4) (hb : 1/4 ≤ b) (hρ : ρ ∈ Icc a b)
    (hs : s ≤ 0) : shift s ρ ∈ Icc a b :=
  shift_mem (convex_Icc a b) ⟨ha, hb⟩ hρ hs

lemma shift_mem_Ioo (ha : a < 1/4) (hb : 1/4 < b) (hρ : ρ ∈ Ioo a b)
    (hs : s ≤ 0) : shift s ρ ∈ Ioo a b :=
  shift_mem (convex_Ioo a b) ⟨ha, hb⟩ hρ hs

private lemma exp_small (hs : s ≤ -32) : Real.exp (s/4) < 1/2000 := by
  have l : (8/3 : ℝ) ≤ Real.exp 1 :=
    le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h : 2000 < Real.exp ((8:ℕ) * (1:ℝ)) := by
    rw [Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) l 8)
  have hs' : s / 4 ≤ -((8:ℕ) * (1:ℝ)) := by norm_num; linear_combination hs / 4
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr hs') ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h

lemma shift_close (hρ : ρ ∈ Icc (-1) 2) (hs : s ≤ -32) :
    |shift s ρ - 1/4| < 1/1000 := by
  rw [shift, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h : |ρ - 1/4| ≤ 2 := abs_le.mpr ⟨by linear_combination hρ.1, by linear_combination hρ.2⟩
  linear_combination Real.exp (s/4) * h + 2 * exp_small hs

lemma hasDerivAt_shift (s ρ : ℝ) :
    HasDerivAt (fun t => shift t ρ) (speed (shift s ρ)) s := by
  have h := (((hasDerivAt_id' s).div_const (4:ℝ)).exp.const_mul (ρ - 1/4)).const_add (1/4)
  convert! h using 1
  unfold speed shift
  ring

/-- Smooth positive gain away from the far boundary, per unit backward time;
see `shift_neg`. -/
def gain (s : ℝ) : ℝ := dslope Real.exp 0 (-s/4) / 16

lemma shift_neg (s ρ : ℝ) : shift (-s) ρ = ρ * Real.exp (-s/4) + s * gain s := by
  have h := sub_smul_dslope Real.exp 0 (-s/4)
  rw [smul_eq_mul, Real.exp_zero] at h
  unfold shift gain
  linear_combination h/4

lemma gain_pos (s : ℝ) : 0 < gain s := by
  unfold gain
  refine div_pos ?_ (by norm_num)
  generalize -s / 4 = t
  by_cases h : t = 0
  · rw [h, dslope_same, Real.deriv_exp]
    exact Real.exp_pos _
  rw [dslope_of_ne _ h, slope_def_field, sub_zero]
  rcases lt_or_gt_of_ne h with l | l
  · exact div_pos_of_neg_of_neg (sub_neg.2 (Real.exp_lt_exp.2 l)) l
  · exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 l)) l

lemma contDiff_gain : ContDiff ℝ ∞ gain := by
  suffices h : ContDiff ℝ ∞ (dslope Real.exp 0) from
    (h.comp (contDiff_id.neg.div_const 4)).div_const 16
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h : t = 0
  · subst t
    obtain ⟨_, hp⟩ := (analyticAt_rexp : AnalyticAt ℝ Real.exp 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun u => (Real.exp u - Real.exp 0) / u) t :=
    (contDiffAt_id.exp.sub contDiffAt_const).div contDiffAt_id h
  apply hq.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h] with u hu
  rw [dslope_of_ne _ hu, slope_def_field, sub_zero]

/-! ## Coordinates -/

/-- Threading field. -/
def X (z : V 4) : V 4 := tx 1 ((-speed (x z)) • ang z)

/-- Flow from `z` for duration `s`. -/
def flow (s : ℝ) (z : V 4) : V 4 :=
  polar (z 0 + s) (shift s (x z)) (ang z)

@[simp] lemma X_zero (z : V 4) : X z 0 = 1 := rfl

lemma sp_X (z : V 4) : sp (X z) = (-speed (x z)) • ang z := sp_tx _ _

lemma fderiv_x_X (hx : x z < 2) : fderiv ℝ x z (X z) = speed (x z) := by
  rw [fderiv_x hx, sp_X, dotProduct_smul, ang_dot hx, smul_eq_mul, mul_one, neg_neg]

lemma fderiv_ang_X (hx : x z < 2) : fderiv ℝ ang z (X z) = 0 := by
  rw [fderiv_ang hx, sp_X, dotProduct_smul, ang_dot hx, smul_eq_mul, mul_one, sub_self, smul_zero]

lemma X_stationary (h : sp z = sp z') : X z = X z' := by
  unfold X x ang
  rw [h]

@[simp] lemma flow_zero (z : V 4) : flow 0 z = z := by
  rw [flow, shift_zero, add_zero, polar_repr]

@[simp] lemma flow_time (s : ℝ) (z : V 4) : flow s z 0 = z 0 + s := rfl

lemma sp_flow_stationary (h : sp z = sp z') (s : ℝ) : sp (flow s z) = sp (flow s z') := by
  simp only [flow, sp_polar, x, ang, h]

lemma x_flow (hx : x z < 2) (hs : shift s (x z) < 2) :
    x (flow s z) = shift s (x z) := x_polar _ hs (rad_ang hx)

lemma ang_flow (hx : x z < 2) (hs : shift s (x z) < 2) :
    ang (flow s z) = ang z := ang_polar _ hs (rad_ang hx)

lemma flow_flow (r : ℝ) (hx : x z < 2) (hs : shift s (x z) < 2) :
    flow r (flow s z) = flow (r+s) z := by
  rw [flow, x_flow hx hs, ang_flow hx hs, flow_time, shift_shift,
    add_assoc, add_comm s, ← flow]

lemma flow_neg_flow (hx : x z < 2) (hs : shift s (x z) < 2) :
    flow (-s) (flow s z) = z := by
  rw [flow_flow _ hx hs, neg_add_cancel, flow_zero]

lemma x_flow_of_nonpos (hx : x z < 2) (hs : s ≤ 0) : x (flow s z) = shift s (x z) :=
  x_flow hx (shift_lt hx hs)

lemma x_flow_lt (hx : x z < 2) (hs : s ≤ 0) : x (flow s z) < 2 :=
  (x_flow_of_nonpos hx hs).trans_lt (shift_lt hx hs)

lemma x_flow_mem {I : Set ℝ} (hc : Convex ℝ I) (hq : 1/4 ∈ I)
    (hx : x z < 2) (hz : x z ∈ I) (hs : s ≤ 0) : x (flow s z) ∈ I := by
  rw [x_flow_of_nonpos hx hs]
  exact shift_mem hc hq hz hs

lemma hasDerivAt_flow (hx : x z < 2) (hs : shift s (x z) < 2) :
    HasDerivAt (fun t => flow t z) (X (flow s z)) s := by
  rw [X, x_flow hx hs, ang_flow hx hs]
  exact ((hasDerivAt_id' s).const_add (z 0)).tx
    (((hasDerivAt_shift s (x z)).const_sub 2).smul_const (ang z))

lemma hasDerivAt_flow_zero (hx : x z < 2) :
    HasDerivAt (fun t => flow t z) (X z) 0 := by
  have h := hasDerivAt_flow hx (shift_lt hx le_rfl)
  rwa [flow_zero] at h

variable {n : ℕ∞ω}

lemma contDiff_speed : ContDiff ℝ n speed :=
  (contDiff_id.sub contDiff_const).div_const _

lemma contDiffAt_X (hx : x z < 2) : ContDiffAt ℝ n X z :=
  contDiffAt_const.tx
    ((contDiff_speed.contDiffAt.comp z (contDiffAt_x hx)).neg.smul (contDiffAt_ang hx))

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E}

lemma contDiffAt_shift {s r : E → ℝ} (hs : ContDiffAt ℝ n s w) (hr : ContDiffAt ℝ n r w) :
    ContDiffAt ℝ n (fun y => shift (s y) (r y)) w :=
  contDiffAt_const.add ((hr.sub contDiffAt_const).mul (hs.div_const 4).exp)

lemma contDiffAt_flow {s : E → ℝ} {p : E → V 4}
    (hs : ContDiffAt ℝ n s w) (hp : ContDiffAt ℝ n p w) (hx : x (p w) < 2) :
    ContDiffAt ℝ n (fun y => flow (s y) (p y)) w :=
  (((contDiff_apply ℝ ℝ 0).contDiffAt.comp w hp).add hs).tx
    ((contDiffAt_const.sub (contDiffAt_shift hs ((contDiffAt_x hx).comp w hp))).smul
      ((contDiffAt_ang hx).comp w hp))
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread
