module

public import OAI.NumberTheory.HeckeWeil.AR.Displ
public import OAI.NumberTheory.HeckeWeil.AR.Flat
public import OAI.NumberTheory.HeckeWeil.AR.Idempotent

/-!
# Read indicators intrinsically by zooming

Steps toward `RecognitionAPI`.

* Ramp limit exists by monotone convergence (`tendsto_ramp`).
* Scalar ramp on the displacement law gives moment convergence, hence
  formula for length and that the limit is an indicator.
* Clipping commutes with lattice operations by distributivity of maximal flats,
  so ramps (hence their limits) do too.
* On intrinsic indicators get the expected limits, via their two-point laws.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

attribute [local instance] displAPI IndicatorObj.intrinsic

variable {X : Type*} [BTCone X] {x y : X} {t r : ℝ}

/-- Ramp ending at `t`, of slope `r` (for `r ≥ 0`), clipped to `[0,1]`. -/
def ramp (x : X) (t r : ℝ) := clip (shift (dil r x) (1 - r * t)) 0 1

lemma ramp_cap (x : X) (t r : ℝ) : InCap 0 1 (ramp x t r) :=
  inCap_clip _ zero_le_one

lemma ramp_repr (x : X) (t : ℝ) (hr : 0 ≤ r) :
    ramp x t r = shift (dil r (shift x (-t) ⊓ 0)) 1 ⊔ 0 := by
  rw [ramp, clip, dil_inf, dil_shift hr, dil_zero, shift_inf, shift_origin,
    shift_shift, anchor_zero, show r * -t + 1 = 1 - r * t by ring]

lemma dil_anti_of_nonpos (hx : x ≤ 0) {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    dil s x ≤ dil r x := by
  have e : dil (s - r) x ≤ 0 := by simpa using dil_mono (s - r) hx
  simpa [← dil_add (sub_nonneg.mpr hrs) hr] using cadd_mono e (le_refl (dil r x))

lemma ramp_anti (x : X) (t : ℝ) {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ramp x t s ≤ ramp x t r := by
  rw [ramp_repr _ _ (hr.trans hrs), ramp_repr _ _ hr]
  exact sup_le_sup (shift_mono _ (dil_anti_of_nonpos inf_le_right hr hrs)) le_rfl

lemma clip_sup_cone (x y : X) (a b : ℝ) :
    clip (x ⊔ y) a b = clip x a b ⊔ clip y a b := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  rw [clip, inf_comm, h.distrib (h.anchor_mem b) hx hy,
    inf_comm _ x, inf_comm _ y, clip, clip, sup_sup_sup_comm _ (anchor a), sup_idem]

lemma MaxFlat.codistrib {Z : Type*} [WBTCone Z] {S : Set Z} (h : MaxFlat S)
    {x y z : Z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z) := by
  symm
  rw [h.distrib (h.sup_mem hx hy) hx hz, inf_eq_right.mpr le_sup_left,
    inf_comm, h.distrib hz hx hy, ← sup_assoc,
    sup_eq_left.mpr (show z ⊓ x ≤ x from inf_le_right), inf_comm]

lemma clip_inf_cone (x y : X) (a b : ℝ) :
    clip (x ⊓ y) a b = clip x a b ⊓ clip y a b := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  rw [clip, clip, clip, sup_comm, sup_comm (x ⊓ _), sup_comm (y ⊓ _),
    ← h.codistrib (h.anchor_mem _) (h.inf_mem hx (h.anchor_mem _)) (h.inf_mem hy (h.anchor_mem _)),
    inf_inf_inf_comm x (anchor b), inf_idem]

/-- Intrinsic break at t. -/
def breakPoint (x : X) (t : ℝ) : X :=
  letI := WBT.cond X
  ⨅ r, ramp x t (max r 0)

lemma tendsto_ramp (x : X) (t : ℝ) :
    Tendsto (ramp x t) atTop (𝓝 (breakPoint x t)) := by
  let := WBT.cond X
  have h : Antitone (fun r => ramp x t (max r 0)) :=
    fun _ _ hrs => ramp_anti x t (le_max_right ..) (max_le_max hrs le_rfl)
  refine (tendsto_atTop_ciInf h ⟨_, forall_mem_range.mpr fun _ => (ramp_cap ..).1⟩).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [max_eq_left hr]

lemma break_cap (x : X) (t : ℝ) : InCap 0 1 (breakPoint x t) :=
  isClosed_Icc.mem_of_tendsto (tendsto_ramp ..) (.of_forall (ramp_cap x t))

namespace Ramp

def real (t r x : ℝ) : ℝ := max 0 (min 1 (r * x + (1 - r * t)))

lemma continuous (t r : ℝ) : Continuous (real t r) := by unfold real; fun_prop

lemma map (x : X) (t : ℝ) (hr : 0 ≤ r) :
    displ 0 (ramp x t r) = (displ 0 x).map (real t r) := by
  have h := displ_scale_dil 0 x hr
  rw [dil_zero] at h
  rw [ramp, clip, anchor, anchor, displ_sup, displ_inf, displ_shift_right, h,
    Measure.map_map, Measure.map_map, Measure.map_map]
  · rfl
  all_goals fun_prop

lemma real_mem (t r x : ℝ) : real t r x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma real_eventually (t x : ℝ) :
    ∀ᶠ r in atTop, real t r x = if t ≤ x then 1 else 0 := by
  rcases le_or_gt t x with h | h
  · filter_upwards [eventually_ge_atTop 0] with r hr
    rw [real, ite_eq_left h, min_eq_left (by linarith [mul_le_mul_of_nonneg_left h hr]),
      max_eq_right zero_le_one]
  · filter_upwards [eventually_ge_atTop (1 / (t - x))] with r hr
    rw [real, ite_eq_right h.not_ge]
    exact max_eq_left (min_le_of_right_le (by linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hr]))

lemma moment (x : X) (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun r => ∫ s, s ^ n ∂displ 0 (ramp x t r)) atTop
      (𝓝 ((displ 0 x).real (Ici t))) := by
  have h : Tendsto (fun r => ∫ s, real t r s ^ n ∂displ 0 x) atTop
      (𝓝 (∫ s, (Ici t).indicator (fun _ => (1 : ℝ)) s ∂displ 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun r => ((continuous t r).pow n).aestronglyMeasurable)
      ?_ (integrable_const _) (.of_forall fun s => ?_)
    · filter_upwards with r
      filter_upwards with s
      obtain ⟨hp, hq⟩ := real_mem t r s
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _)]
      exact pow_le_one₀ hp hq
    · apply tendsto_const_nhds.congr'
      filter_upwards [real_eventually t s] with r hr
      rw [hr, indicator_apply]
      simp only [mem_Ici]
      split_ifs
      · rw [one_pow]
      · rw [zero_pow hn]
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [map x t hr, integral_map (continuous ..).measurable.aemeasurable (by fun_prop)]

end Ramp

lemma break_len (x : X) (t : ℝ) :
    len (breakPoint x t) = (displ 0 x).real (Ici t) := by
  apply tendsto_nhds_unique (tendsto_ramp x t).len
  simpa only [pow_one, displ_mean, len_zero, sub_zero] using Ramp.moment x t 1 (by decide)

lemma break_ind (x : X) (t : ℝ) : IsInd (breakPoint x t) := by
  refine ⟨anchor_zero.symm.trans_le (break_cap ..).1, (break_cap ..).2, ?_⟩
  rw [break_len]
  apply tendsto_nhds_unique ((tendsto_ramp x t).size.pow 2)
  simpa only [displ_area, area_bt, dist_origin_left] using Ramp.moment x t 2 (by decide)

lemma break_sup (x y : X) (t : ℝ) :
    breakPoint (x ⊔ y) t = breakPoint x t ⊔ breakPoint y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).sup_nhds (tendsto_ramp ..)) (.of_forall fun r =>
      by simp only [ramp, dil_sup, shift_sup, clip_sup_cone])

lemma break_inf (x y : X) (t : ℝ) :
    breakPoint (x ⊓ y) t = breakPoint x t ⊓ breakPoint y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).inf_nhds (tendsto_ramp ..)) (.of_forall fun r =>
      by simp only [ramp, dil_inf, shift_inf, clip_inf_cone])

lemma break_anti (x : X) : Antitone (breakPoint x) := by
  intro s t h
  apply le_of_tendsto_of_tendsto (tendsto_ramp ..) (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact clip_mono _ _ (monotone_shift _ (sub_le_sub_left (mul_le_mul_of_nonneg_left h hr) _))

lemma break_shift (x : X) (s t : ℝ) :
    breakPoint (shift x s) t = breakPoint x (t - s) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..) (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [ramp, ramp, dil_shift hr, shift_shift, show r * s + (1 - r * t) = 1 - r * (t - s) by ring]

lemma break_dil (x : X) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    breakPoint (dil s x) t = breakPoint x (t / s) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).comp (tendsto_id.atTop_mul_const hs))
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [Function.comp_apply, id_eq, ramp, ramp, dil_dil hr hs.le, mul_assoc, mul_div_cancel₀ t hs.ne']

lemma displ_nonneg (h : 0 ≤ x) : ∀ᵐ t ∂displ 0 x, 0 ≤ t := by
  have e := displ_le (show 0 ≤ shift x 0 by simpa)
  rw [← displ_rev] at e
  simpa using ae_of_ae_map measurable_neg.aemeasurable e

lemma IsInd.bernoulli (h : IsInd x) : ∀ᵐ t ∂displ 0 x, t = 0 ∨ t = 1 := by
  have e : (fun t : ℝ => t ^ 2) =ᵐ[displ 0 x] (fun t => t) := by
    apply (integral_eq_iff_of_ae_le (displ_sq ..) (displ_int ..) _).mp
    · rw [displ_area, area_bt, dist_origin_left, h.2.2, displ_mean, len_zero, sub_zero]
    · filter_upwards [displ_nonneg h.1, displ_le h.2.1] with t hp hq
      nlinarith
  filter_upwards [e] with t ht
  rw [show t = 1 ↔ t - 1 = 0 from sub_eq_zero.symm, ← mul_eq_zero]
  linarith

lemma IsInd.len_break_of_mem (h : IsInd x) (ht : 0 < t) (ht' : t ≤ 1) :
    len (breakPoint x t) = len x := by
  rw [break_len]
  have e : (∫ z, (Ici t).indicator (fun _ => (1 : ℝ)) z ∂displ 0 x) =
      ∫ z, z ∂displ 0 x := by
    apply integral_congr_ae
    filter_upwards [h.bernoulli] with z hz
    rcases hz with rfl | rfl
    · rw [indicator_of_notMem (mt mem_Ici.mp ht.not_ge)]
    · rw [indicator_of_mem (mem_Ici.mpr ht')]
  rwa [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one, displ_mean,
    len_zero, sub_zero] at e

/-- Zooming at `1` returns the indicator itself: length unchanged,
ramp decreasing from `r=1`. -/
lemma IsInd.break_one (h : IsInd x) : breakPoint x 1 = x := by
  apply eq_of_len_eq _ (h.len_break_of_mem zero_lt_one le_rfl)
  apply le_of_tendsto (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 1] with r hr
  refine (ramp_anti _ _ zero_le_one hr).trans_eq ?_
  rw [ramp, mul_one, sub_self, dil_one, shift_zero, h.cap.clip_eq]

lemma IsInd.break_eq (h : IsInd x) (t : ℝ) :
    breakPoint x t = if t ≤ 0 then anchor 1 else if t ≤ 1 then x else 0 := by
  split_ifs with htt ht
  · apply eq_of_len_eq (break_ind x t).2.1
    rw [break_len, len_anchor, mul_one, ← displ_mass 0 x]
    unfold Measure.real
    rw [measure_congr (show Ici t =ᵐ[displ 0 x] univ from by
      filter_upwards [displ_nonneg h.1] with z hz
      exact propext (iff_of_true (htt.trans hz) trivial))]
  · exact (eq_of_len_eq (h.break_one.symm.trans_le (break_anti x ht))
      (h.len_break_of_mem (not_le.mp htt) ht).symm).symm
  · symm
    apply eq_of_len_eq (break_ind x t).1
    rw [len_zero, break_len,
      Measure.real, measure_congr (show Ici t =ᵐ[displ 0 x] (∅ : Set ℝ) from by
        filter_upwards [displ_le h.2.1] with z hz
        exact propext (iff_of_false (hz.trans_lt (not_le.mp ht)).not_ge (fun h => h))),
      measure_empty, ENNReal.toReal_zero]

end OAI.NumberTheory.HeckeWeil.AR
