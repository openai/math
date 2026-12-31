module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Chamber clock convention (ADS)

`Ax.efLog m r` is the logarithmic term used for the Schwarzschild EF time
at mass m near one. Our cap has time pointing to the physical past.
In the cap chart (stationary comparison) r≥2.4,
`tEF = −t − efLog m r`, `u = tEF − r`, with t the compact EXTERIOR time.
Also used is `−t − efCut m r`, exactly −t for large r.
The clocks at finite m can also involve near-identity retimings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
open Real
open scoped ContDiff
noncomputable section

open scoped RealArith

private def speed (x : ℝ) :=
  (smoothTransition (-x) + (1 - smoothTransition x)) / 2

private lemma speed_cd : ContDiff ℝ ∞ speed :=
  ((smoothTransition.contDiff.comp contDiff_id.neg).add
    (contDiff_const.sub smoothTransition.contDiff)).div_const _

/-- Smooth min(x,0), slope in [0,1], exact for |x|≥1. -/
public def softNeg (x : ℝ) : ℝ :=
  ∫ y in (1:ℝ)..x, speed y

private lemma soft_deriv (x : ℝ) : HasDerivAt softNeg (speed x) x :=
  let h := speed_cd.continuous
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter ..) h.continuousAt

public lemma softNeg_cd : ContDiff ℝ ∞ softNeg :=
  contDiff_infty_iff_deriv.mpr
    ⟨fun x => (soft_deriv x).differentiableAt,
      funext (fun x => (soft_deriv x).deriv) ▸ speed_cd⟩

public lemma softNeg_deriv_mem (x : ℝ) : deriv softNeg x ∈ Set.Icc (0:ℝ) 1 := by
  rw [(soft_deriv x).deriv, speed]
  constructor
  · rarith [smoothTransition.nonneg (-x), smoothTransition.le_one x]
  · rarith [smoothTransition.nonneg x, smoothTransition.le_one (-x)]

public lemma softNeg_zero {x : ℝ} (h : 1 ≤ x) : softNeg x = 0 := by
  unfold softNeg
  have e : Set.EqOn speed (fun _ => 0) (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le h]
    intro y hy
    rw [speed, smoothTransition.zero_of_nonpos (neg_nonpos.mpr (zero_le_one.trans hy.1)),
      smoothTransition.one_of_one_le hy.1]
    norm_num
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_zero]

public lemma softNeg_reflect (x : ℝ) : softNeg x = x + softNeg (-x) := by
  let f := fun y => softNeg y - (y + softNeg (-y))
  have hd (y : ℝ) : HasDerivAt f 0 y := by
    have hn := (soft_deriv (-y)).comp y (hasDerivAt_id' y).neg
    apply ((soft_deriv y).sub ((hasDerivAt_id' y).add hn)).congr_deriv
    simp only [speed, neg_neg]
    rarith
  have hf : f 0 = 0 := by simp [f]
  exact sub_eq_zero.mp
    ((is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0).trans hf)

public lemma softNeg_self {x : ℝ} (h : x ≤ -1) : softNeg x = x := by
  rw [softNeg_reflect, softNeg_zero (le_neg.mpr h), add_zero]

namespace Ax
open Filter

@[expose] public section

def efLog (m r : ℝ) : ℝ :=
  2 * m * Real.log (r/2 - m)

def efCut (m r : ℝ) : ℝ :=
  softNeg (10 * efLog m r) / 10

/-- Gap between the logarithmic shift and its compactly supported version. -/
def efGap (m r : ℝ) : ℝ :=
  if r < 3 then 0 else efLog m r - efCut m r

lemma efLog_deriv {m r : ℝ} (hr : 2 * m < r) :
    HasDerivAt (efLog m) (2 * m / (r - 2 * m)) r := by
  have d : 0 < r/2 - m := by rarith [hr]
  apply ((((hasDerivAt_id' r).div_const 2).sub_const m).log d.ne').const_mul _ |>.congr_deriv
  rw [show r/2-m = (r-2*m)/2 by rarith, div_div_div_cancel_right₀ (by norm_num)]
  rarith

lemma efCut_deriv_mem {m r : ℝ} (hm : 0 ≤ m) (hr : 2 * m < r) :
    deriv (efCut m) r ∈ Set.Icc (0:ℝ) (2 * m / (r - 2*m)) := by
  let z := 10 * efLog m r
  have h := (softNeg_cd.differentiable (by simp) z).hasDerivAt
  have d := (h.comp r ((efLog_deriv hr).const_mul 10)).div_const 10
  have e : HasDerivAt (efCut m) (deriv softNeg z * (2 * m / (r - 2*m))) r :=
    d.congr_deriv (by unfold z; rarith)
  rw [e.deriv]
  have w : 0 ≤ 2*m / (r - 2*m) :=
    div_nonneg (mul_nonneg (by norm_num) hm) (sub_nonneg.mpr hr.le)
  exact ⟨mul_nonneg (softNeg_deriv_mem z).1 w,
    mul_le_of_le_one_left w (softNeg_deriv_mem z).2⟩

variable {m r : ℝ}

lemma efLog_cd (hr : 2 * m < r) :
    ContDiffAt ℝ ∞ (Function.uncurry efLog) (m,r) :=
  (contDiffAt_const.mul contDiffAt_fst).mul
    (((contDiffAt_snd.div_const _).sub contDiffAt_fst).log
      (ne_of_gt (show 0 < r/2-m by rarith [hr])))

lemma efCut_cd (hr : 2 * m < r) :
    ContDiffAt ℝ ∞ (Function.uncurry efCut) (m,r) :=
  (softNeg_cd.contDiffAt.comp _ (contDiffAt_const.mul (efLog_cd hr))).div_const _

variable (hm : |m - 1| < 1/20)
include hm

lemma efCut_near (hr : 2 * m < r) (hs : r ≤ 37/10) :
    efCut m r = efLog m r := by
  have hm := (abs_lt.mp hm).1
  have h : log (r/2-m) ≤ -1/10 := by
    have hp : 0 < r/2-m := by rarith [hr]
    rarith [Real.log_le_sub_one_of_pos hp, hs, hm]
  have h' : 10 * efLog m r ≤ -1 := by
    have hp : 0 ≤ m := by rarith [hm]
    unfold efLog
    rarith [hp*h, hm]
  rw [efCut, softNeg_self h']
  rarith

lemma efCut_far (hr : 9/2 ≤ r) :
    efCut m r = 0 := by
  have hm := abs_lt.mp hm
  have hp : 6/5 ≤ r/2-m := by rarith [hm.2, hr]
  have h : 1/10 ≤ log (r/2-m) := calc
    _ ≤ log (6/5) := le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))
    _ ≤ _ := Real.log_le_log (by norm_num) hp
  have h' : 1 ≤ 10 * efLog m r := by
    have hp : 0 ≤ m := by rarith [hm.1]
    unfold efLog
    rarith [hp*h, hm.1]
  rw [efCut, softNeg_zero h', zero_div]

lemma efGap_eq (hr : 2 * m < r) :
    efGap m r = efLog m r - efCut m r := by
  by_cases h : r < 3
  · rw [efGap, ite_eq_left h, efCut_near hm hr (by rarith [h]), sub_self]
  · rw [efGap, ite_eq_right h]

lemma efGap_far (hr : 9/2 ≤ r) :
    efGap m r = efLog m r := by
  rw [efGap, ite_eq_right (by intro h; rarith [h, hr]), efCut_far hm hr, sub_zero]

lemma efGap_near (hr : r ≤ 37/10) : efGap m r = 0 := by
  unfold efGap
  split
  · rfl
  · next h =>
      rw [efCut_near hm (by rarith [(abs_lt.mp hm).2, le_of_not_gt h]) hr, sub_self]

lemma efGap_cd (r : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry efGap) (m,r) := by
  have hn : ∀ᶠ p : ℝ × ℝ in nhds (m,r), |p.1-1| < 1/20 :=
    ((continuous_fst.sub continuous_const).abs.continuousAt).eventually (gt_mem_nhds hm)
  by_cases hr : r < 37/10
  · refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hn, continuous_snd.continuousAt (gt_mem_nhds hr)] with p hp h
    exact efGap_near hp (le_of_lt h)
  · have h : 2*m < r := by rarith [(abs_lt.mp hm).2, le_of_not_gt hr]
    apply ((efLog_cd h).sub (efCut_cd h)).congr_of_eventuallyEq
    filter_upwards [hn, (continuous_const.mul continuous_fst).continuousAt.eventually_lt
      continuous_snd.continuousAt h] with p hp h
    exact efGap_eq hp h

end
end Ax

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
