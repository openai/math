module

public import OAI.NumberTheory.HeckeWeil.AR.Call
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Area formula metric compatibility. -/
structure AreaMetric (X : Type*) [ShiftLat X] [MetricSpace X] : Prop where
  integrable (x y : X) : IntegrableOn (call x y) (Ioi 0)
  dist_sq (x y : X) :
    dist x y ^ 2 = 2 * ((∫ t in Ioi 0, call x y t) + ∫ t in Ioi 0, call y x t)

variable {X : Type*} [ShiftLat X]

lemma call_cont (x y : X) : Continuous (call x y) :=
  LipschitzWith.continuous (K := ⟨rate X, rate_nonneg⟩) (.of_dist_le_mul
    fun s t => by rw [Real.dist_eq, Real.dist_eq]; exact call_slope x y s t)

lemma gap_inf_right_sum (a b c : X) :
    gap a (b ⊓ c) = gap a b + gap (a ⊓ b) c := by
  rw [gap_eq, gap_eq, gap_eq, inf_assoc]
  ring

lemma gap_sup_of_le (x y z : X) (h : y ≤ z) :
    gap (x ⊔ y) z = gap x z := by
  rw [gap_eq_sup, gap_eq_sup, sup_assoc, sup_eq_right.mpr h]

lemma gap_inf_of_le (x y z : X) (h : z ≤ y) :
    gap z (x ⊓ y) = gap z x := by
  rw [gap_eq, gap_eq, inf_left_comm, inf_eq_left.mpr h, inf_comm]

/-- Key identity for the diagonal equality. -/
lemma call_inf_sup (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call (x ⊓ y) (x ⊔ y) s = call x y s + call y x s := by
  have e : gap (x ⊔ y) (shift x s) = gap y (shift x s) := by
    rw [sup_comm]
    exact gap_sup_of_le _ _ _ (le_shift x hs)
  unfold call
  rw [shift_inf, gap_inf_right_sum, e]
  congr 1
  exact le_antisymm ((gap_mono_left inf_le_left _).trans_eq
    (gap_sup_of_le _ _ _ (le_shift y hs))) (gap_mono_left
      (le_inf le_sup_left (le_shift x hs)) _)

lemma call_lower (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call (x ⊓ y) y s = call x y s := by
  rw [call, shift_inf, gap_inf_of_le _ _ _ (le_shift y hs), call]

lemma call_upper (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    call x (x ⊔ y) s = call x y s := by
  rw [sup_comm, call, gap_sup_of_le _ _ _ (le_shift x hs), call]

lemma call_of_le {x y : X} (h : x ≤ y) {s : ℝ} (hs : 0 ≤ s) :
    call y x s = 0 := gap_of_le (h.trans (le_shift y hs))

/-- Doubled area in one direction. -/
def callCost (x y : X) : ℝ := 2 * ∫ t in Ioi 0, call x y t

lemma callCost_nonneg (x y : X) : 0 ≤ callCost x y :=
  mul_nonneg (by norm_num) (integral_nonneg (call_nonneg _ _))

lemma callCost_ext {x y z w : X} (h : ∀ s, 0 ≤ s → call x y s = call z w s) :
    callCost x y = callCost z w :=
  congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi fun s hs => h s (le_of_lt hs))

lemma callCost_lower (x y : X) : callCost (x ⊓ y) y = callCost x y :=
  callCost_ext fun _ => call_lower x y

lemma callCost_upper (x y : X) : callCost x (x ⊔ y) = callCost x y :=
  callCost_ext fun _ => call_upper x y

lemma callCost_of_le {x y : X} (h : x ≤ y) : callCost y x = 0 := by
  have k : Set.EqOn (call y x) (fun _ => 0) (Ioi 0) := fun _ hs => call_of_le h (le_of_lt hs)
  rw [callCost, setIntegral_congr_fun measurableSet_Ioi k]
  simp

/-- Area finiteness. -/
def CallsIntegrable (X : Type*) [ShiftLat X] : Prop :=
  ∀ x y : X, IntegrableOn (call x y) (Ioi 0)

namespace CallsIntegrable

variable (H : CallsIntegrable X)
include H

lemma callCost_inf_sup (x y : X) :
    callCost (x ⊓ y) (x ⊔ y) = callCost x y + callCost y x := by
  unfold callCost
  rw [← mul_add, ← integral_add (H ..) (H ..)]
  exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi
    fun _ hs => call_inf_sup _ _ (le_of_lt hs))

lemma callCost_sort (x y z w : X) :
    callCost (x ⊓ y) (z ⊓ w) + callCost (x ⊔ y) (z ⊔ w) ≤ callCost x z + callCost y w := by
  unfold callCost
  rw [← mul_add, ← mul_add, ← integral_add (H ..) (H ..), ← integral_add (H ..) (H ..)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono ((H ..).add (H ..)) ((H ..).add (H ..)) (call_sort _ _ _ _))
    (by norm_num)

lemma callCost_shift (x y : X) (s : ℝ) :
    callCost (shift x s) y = callCost x y - 2 * ∫ t in (0 : ℝ)..s, call x y t := by
  unfold callCost
  rw [← mul_sub]
  congr 1
  apply tendsto_nhds_unique_of_eventuallyEq
    (intervalIntegral_tendsto_integral_Ioi _ (H _ _) tendsto_id)
    ((intervalIntegral_tendsto_integral_Ioi _ (H _ _)
      (tendsto_atTop_add_const_left _ s tendsto_id)).sub_const _)
  filter_upwards with t
  simp only [call_shift_left, id_eq, intervalIntegral.integral_comp_add_left, add_zero]
  rw [eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((call_cont ..).intervalIntegrable ..) ((call_cont ..).intervalIntegrable ..)

lemma callCost_tail (x y : X) :
    Tendsto (fun s => callCost (shift x s) y) atTop (𝓝 0) := by
  simp only [H.callCost_shift]
  unfold callCost
  simpa only [sub_self, id_eq] using
    ((intervalIntegral_tendsto_integral_Ioi _ (H x y) tendsto_id).const_mul 2).const_sub
      (2 * ∫ t in Ioi 0, call x y t)

end CallsIntegrable

lemma callCost_slide (x y : X) (s : ℝ) :
    callCost y (shift x s) = callCost (shift y (-s)) x :=
  callCost_ext fun t _ => by rw [call_shift_left, call_shift_right, sub_eq_add_neg, add_comm]

/-- Axial formula from integrating call parity. -/
lemma CallsIntegrable.callCost_sum_shift (H : CallsIntegrable X) (x y : X) (s : ℝ) :
    callCost (shift x s) y + callCost y (shift x s) =
      (callCost x y + callCost y x) + 2 * s * (len x - len y) + rate X * s ^ 2 := by
  have h : (∫ t in (0 : ℝ)..s, call x y t) -
      (∫ t in (0 : ℝ)..s, call y x (-t)) =
      ∫ t in (0 : ℝ)..s, len y - len x - rate X * t := by
    rw [← intervalIntegral.integral_sub ((call_cont ..).intervalIntegrable ..)
      ((show Continuous (fun t => call y x (-t)) from
        (call_cont ..).comp continuous_neg).intervalIntegrable ..)]
    simp only [call_sub_rev]
  rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm 0 (-s),
    intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul] at h
  · rw [callCost_slide, H.callCost_shift, H.callCost_shift]
    linarith
  · exact continuous_const.intervalIntegrable ..
  · exact (continuous_const.mul continuous_id).intervalIntegrable ..

variable [MetricSpace X]

namespace AreaMetric

lemma of_ennreal (H : ∀ x y : X, ENNReal.ofReal (dist x y ^ 2) =
    2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (call x y t) + ENNReal.ofReal (call y x t)) :
    AreaMetric X := by
  have hm (x y : X) : Measurable (fun t => ENNReal.ofReal (call x y t)) :=
    (call_cont ..).measurable.ennreal_ofReal
  simp only [lintegral_add_left (hm ..)] at H
  have hp (x y : X) : 0 ≤ᵐ[volume.restrict (Ioi 0)] call x y :=
    .of_forall (call_nonneg _ _)
  have hi (x y : X) : IntegrableOn (call x y) (Ioi 0) :=
    ⟨(call_cont ..).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hp ..)).mpr
      (lt_of_le_of_lt (le_self_add.trans ((le_mul_of_one_le_left' (by norm_num)).trans
        (H x y).ge)) ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, fun x y => ?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (mul_nonneg (by norm_num)
    (add_nonneg (integral_nonneg_of_ae (hp ..)) (integral_nonneg_of_ae (hp ..))))).mp
  rw [H, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_add
      (integral_nonneg_of_ae (hp ..)) (integral_nonneg_of_ae (hp ..)),
    ofReal_integral_eq_lintegral_ofReal (hi ..) (hp ..),
    ofReal_integral_eq_lintegral_ofReal (hi ..) (hp ..)]

variable (H : AreaMetric X)
include H

lemma calls : CallsIntegrable X := H.integrable

lemma cost (x y : X) :
    dist x y ^ 2 = callCost x y + callCost y x :=
  (H.dist_sq x y).trans (mul_add ..)

lemma cost_of_le {x y : X} (h : x ≤ y) : dist x y ^ 2 = callCost x y := by
  rw [H.cost, callCost_of_le h, add_zero]

lemma sort (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2 := by
  simp only [H.cost]
  rw [add_add_add_comm, add_add_add_comm (callCost x z)]
  exact add_le_add (H.calls.callCost_sort ..) (H.calls.callCost_sort ..)

lemma diagonal (x y : X) : dist (x ⊓ y) (x ⊔ y) ^ 2 = dist x y ^ 2 := by
  rw [H.cost_of_le inf_le_sup, H.calls.callCost_inf_sup, H.cost]

lemma axial (x y : X) (s : ℝ) : dist (shift x s) y ^ 2 =
    dist x y ^ 2 + 2 * s * (len x - len y) + rate X * s ^ 2 := by
  rw [H.cost, H.calls.callCost_sum_shift, H.cost]

lemma dist_moved (x : X) (s : ℝ) :
    dist (shift x s) x = √(rate X) * |s| := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), H.axial, dist_self,
    mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]
  ring

lemma len_bound (x y : X) : len x - len y ≤ √(rate X) * dist x y := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle (shift x 1) x y) 2
  rw [H.axial, H.dist_moved, abs_one, mul_one, mul_one, add_sq, Real.sq_sqrt rate_nonneg] at h
  linarith

lemma d1_bound (x y : X) : d1 x y ≤ √(rate X) * dist x y := by
  rw [d1_eq_sub, ← (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (H.diagonal x y), dist_comm]
  exact H.len_bound ..

lemma tendsto_ceiling (x y : X) :
    Tendsto (fun t => shift x t ⊓ y) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (H.calls.callCost_tail x y).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun t => by
    rw [← callCost_lower, ← H.cost_of_le inf_le_right, Real.sqrt_sq dist_nonneg]

lemma tendsto_floor (x y : X) :
    Tendsto (fun t => y ⊔ shift x (-t)) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (H.calls.callCost_tail y x).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun t => by
    rw [dist_comm, ← Real.sqrt_sq (dist_nonneg (x := y)), H.cost_of_le le_sup_left,
      callCost_upper, callCost_slide, neg_neg]

lemma dense : Dense {x : X | Capped x} := by
  intro x
  refine isClosed_closure.mem_of_tendsto (H.tendsto_ceiling 0 x) (.of_forall fun t => ?_)
  apply isClosed_closure.mem_of_tendsto (H.tendsto_floor 0 _)
  filter_upwards [eventually_ge_atTop (-t)] with s hs
  exact subset_closure ⟨-s, t, le_sup_right, sup_le inf_le_left
    (monotone_shift 0 (neg_le.mp hs))⟩

end AreaMetric

end OAI.NumberTheory.HeckeWeil.AR
