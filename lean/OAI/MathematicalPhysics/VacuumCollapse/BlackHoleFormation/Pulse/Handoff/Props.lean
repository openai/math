module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Delay
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Profile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Properties of handoff shifts

In particular the chart change is smooth despite crossing the horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter Kerr Kerr.Model
open scoped ContDiff Topology

variable {r : ℝ}

public lemma cap_inner (h : 38 / 100 ≤ r) : cap r = r ^ 2 := by
  rw [cap, blend_inner h, add_neg_cancel, zero_div, neg_one_mul, zero_sub, neg_neg]

public lemma cap_far (h : r ≤ 1 / 5) : cap r = 2 / (1 - 2 * r) - r ^ 2 := by
  rw [cap, blend_far h, one_add_one_eq_two, one_mul]

public lemma slope_hi (h : 38 / 100 ≤ r) : slope r = 1 := by
  rw [slope, cap_inner h, div_self (pow_ne_zero _ (lt_of_lt_of_le (by norm_num) h).ne')]

public lemma one_le_slope (hr : 0 < r) : 1 ≤ slope r := by
  rcases le_total (38 / 100) r with h | h
  · exact (slope_hi h).ge
  have h₁ : 0 < 1 - 2 * r := by linarith only [h]
  have h₂ := P_lt_one zero_small
    (show r ∈ band from ⟨lt_trans (by norm_num) hr, lt_of_le_of_lt h (by norm_num)⟩)
  have h₃ : 0 ≤ 1 + blend r := neg_le_iff_add_nonneg'.mp (blend_mem r).1
  rw [slope, cap, le_div_iff₀ (pow_pos hr _), le_sub_iff_add_le, ← add_mul,
    le_div_iff₀ h₁, mul_assoc, ← P_zero]
  exact mul_le_of_le_one_right h₃ h₂.le

public lemma cd_cap : ContDiff ℝ ∞ cap := by
  refine contDiff_iff_contDiffAt.mpr fun r => ?_
  rcases le_or_gt r (38 / 100) with h | h
  · have hb := contDiff_blend.contDiffAt (x := r)
    exact ((contDiffAt_const.add hb).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      (gap_ne (h.trans_lt (by norm_num)))).sub (hb.mul (contDiffAt_id.pow _))
  · exact (contDiffAt_id.pow 2).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun _ h => cap_inner h.le)

lemma cd_slope (hr : r ≠ 0) : ContDiffAt ℝ ∞ slope r :=
  cd_cap.contDiffAt.div (contDiffAt_id.pow _) (pow_ne_zero _ hr)

lemma cd_slopeOn : ContDiffOn ℝ ∞ slope (Ioi 0) :=
  fun _ hr => (cd_slope (ne_of_gt hr)).contDiffWithinAt

lemma int_slope {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable slope MeasureTheory.volume a b :=
  (cd_slopeOn.continuousOn.mono
    (fun _ hy => (lt_min ha hb).trans_le hy.1)).intervalIntegrable

public lemma hasDerivAt_vShift (hr : 0 < r) :
    HasDerivAt vShift (-slope r) r := by
  exact (intervalIntegral.integral_hasDerivAt_right (int_slope (by norm_num) hr)
    (cd_slopeOn.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi _ hr)
    (cd_slope hr.ne').continuousAt).const_sub 1

public lemma contDiffAt_vShift (hr : 0 < r) :
    ContDiffAt ℝ ∞ vShift r := by
  have hon : ContDiffOn ℝ ∞ vShift (Ioi 0) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
      ⟨fun _ hr => (hasDerivAt_vShift hr).differentiableAt.differentiableWithinAt,
        cd_slopeOn.neg.congr (fun _ hr => (hasDerivAt_vShift hr).deriv)⟩
  exact hon.contDiffAt (Ioi_mem_nhds hr)

public lemma vShift_hi (hr : 38 / 100 ≤ r) : vShift r = 1.5 - r := by
  have he (y) (hy : y ∈ uIcc (1 / 2) r) : slope y = 1 :=
    slope_hi ((le_min (by norm_num) hr).trans hy.1)
  rw [vShift, intervalIntegral.integral_congr he,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

public lemma vShift_ge (hr : 0 < r) : 1.5 - r ≤ vShift r := by
  rcases le_total (1 / 2) r with h | h
  · exact (vShift_hi (le_trans (by norm_num) h)).ge
  have H : (∫ _ in r..(1 / 2), (1 : ℝ)) ≤ ∫ y in r..(1 / 2), slope y :=
    intervalIntegral.integral_mono_on h intervalIntegrable_const (int_slope hr (by norm_num))
      (fun _ hy => one_le_slope (hr.trans_le hy.1))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at H
  rw [vShift, intervalIntegral.integral_symm]
  linarith only [H]

lemma cd_rate : ContDiff ℝ ∞ rate :=
  (contDiff_s 0).neg.sub ((contDiff_const.mul contDiff_id).mul cd_cap)

public lemma hasDerivAt_twirl (r : ℝ) : HasDerivAt twirl (rate r) r :=
  intervalIntegral.integral_hasDerivAt_right (cd_rate.continuous.intervalIntegrable ..)
    (cd_rate.continuous.continuousOn.stronglyMeasurableAtFilter isOpen_univ _ (mem_univ r))
    cd_rate.continuous.continuousAt

public lemma contDiff_twirl : ContDiff ℝ ∞ twirl := by
  rw [contDiff_infty_iff_deriv, show deriv twirl = rate from funext fun r =>
    (hasDerivAt_twirl r).deriv]
  exact ⟨fun r => (hasDerivAt_twirl r).differentiableAt, cd_rate⟩

/-- In the asymptotic region the retarded shift `delay − vShift` is
`offset − x`. In particular it is regular at zero. -/
@[expose] public def offset : ℝ :=
  delay (1 / 10) - vShift (1 / 10) + 1 / 10

public lemma delay_sub_vShift (hr : 0 < r) (hr' : r < 1 / 5) :
    delay r - vShift r = offset - r := by
  let f (y) := delay y - vShift y + y
  have h (y) (hy : y ∈ Ioo (0 : ℝ) (1 / 5)) : HasDerivAt f 0 y := by
    convert! ((deriv_delay hy.1.ne' (gap_ne (hy.2.trans (by norm_num)))).sub
      (hasDerivAt_vShift hy.1)).add (hasDerivAt_id' y) using 1
    rw [slope, cap_far hy.2.le, sub_div,
      div_self (pow_ne_zero _ hy.1.ne'), half_gap]
    ring
  rw [eq_sub_iff_add_eq]
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (h y hy).deriv)
    (show r ∈ Ioo (0 : ℝ) (1 / 5) from ⟨hr, hr'⟩)
    (show 1 / 10 ∈ Ioo (0 : ℝ) (1 / 5) by constructor <;> norm_num)

public lemma tendsto_mul_delay : Tendsto (fun x => x * delay x) (𝓝[>] 0) (𝓝 2) := by
  have h₁ : Tendsto (fun x => Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h₂ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₃ := (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (h₂.const_mul 2)).log (by norm_num)).mul h₂
  have h₄ := (tendsto_const_nhds (x := (2 : ℝ))).add ((h₃.sub h₁).const_mul 4)
  simp only [mul_zero, sub_zero, add_zero] at h₄
  refine h₄.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  rw [delay, Real.log_div (gap_ne hx.2) hx.1.ne']
  linear_combination -2 * (div_self hx.1.ne')

public lemma tendsto_mul_vShift : Tendsto (fun x => x * vShift x) (𝓝[>] 0) (𝓝 2) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t := tendsto_mul_delay.sub (h.mul ((tendsto_const_nhds (x := offset)).sub h))
  rw [zero_mul, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 5 by norm_num)] with x hx
  rw [← delay_sub_vShift hx.1 hx.2, mul_sub, sub_sub_cancel]

public lemma tendsto_vShift : Tendsto vShift (𝓝[>] 0) atTop := by
  refine (tendsto_mul_vShift.pos_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mul_comm x, mul_assoc, mul_inv_cancel₀ (ne_of_gt hx), mul_one]

public lemma tendsto_mul_slope :
    Tendsto (fun x => slope x * x ^ 2) (𝓝[>] 0) (𝓝 2) := by
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (cd_cap.continuous.continuousAt (x := 0))
  rw [show cap 0 = 2 by rw [cap_far (by norm_num)]; norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope, div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hx))]

public lemma vShift_anti : AntitoneOn vShift (Ioi 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun _ hr => (contDiffAt_vShift hr).continuousAt.continuousWithinAt)
    (fun _ hr => (hasDerivAt_vShift (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun _ hr => by
      rw [(hasDerivAt_vShift (interior_subset hr)).deriv]
      exact neg_nonpos.mpr (zero_le_one.trans (one_le_slope (interior_subset hr))))

variable (a : V 3) {z : V 4}

lemma time_cd : ContDiff ℝ ∞ (fun z : V 4 => z 0) :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff

public lemma contDiffAt_radial (hz : x z ∈ Ioo 0 2) :
    ContDiffAt ℝ ∞ (radial a) z :=
  contDiffAt_polar
    (time_cd.contDiffAt.add ((contDiffAt_vShift hz.1).comp z (contDiffAt_x hz.2)))
    (contDiffAt_x hz.2)
    (contDiffAt_rot contDiffAt_const
      (contDiff_twirl.contDiffAt.comp z (contDiffAt_x hz.2))
      (contDiffAt_ang hz.2))

public lemma contDiffAt_radInv (hz : x z ∈ Ioo 0 2) :
    ContDiffAt ℝ ∞ (radInv a) z :=
  contDiffAt_polar
    (time_cd.contDiffAt.sub ((contDiffAt_vShift hz.1).comp z (contDiffAt_x hz.2)))
    (contDiffAt_x hz.2)
    (contDiffAt_rot contDiffAt_const
      (contDiff_twirl.contDiffAt.comp z (contDiffAt_x hz.2)).neg
      (contDiffAt_ang hz.2))

/-- Change from cylinder to advanced chart, on their positive-depth overlap. -/
@[expose] public def transition : OpenPartialHomeomorph (V 4) (V 4) where
  source := {z | x z ∈ Ioo 0 2}
  target := {z | x z ∈ Ioo 0 2}
  toFun := radial a
  invFun := radInv a
  map_source' z hz := show x (radial a z) ∈ Ioo 0 2 by rw [x_radial a hz.2]; exact hz
  map_target' z hz := show x (radInv a z) ∈ Ioo 0 2 by rw [x_radInv a hz.2]; exact hz
  left_inv' _ hz := radInv_radial a hz.2
  right_inv' _ hz := radial_radInv a hz.2
  continuousOn_toFun _ hz := (contDiffAt_radial a hz).continuousAt.continuousWithinAt
  continuousOn_invFun _ hz := (contDiffAt_radInv a hz).continuousAt.continuousWithinAt
  open_source := isOpen_Ioo.preimage continuous_x
  open_target := isOpen_Ioo.preimage continuous_x

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
