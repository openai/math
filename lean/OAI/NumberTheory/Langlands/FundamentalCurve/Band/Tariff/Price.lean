module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Scalar

/-! Density at zero: take average costs on (0,r], ultralimit as r↓0. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory Filter Set Topology TimeGroup

namespace Tariff

variable {L : Scalar → Scalar → ℝ → ℝ} (h : Tariff L)

def rate (L : Scalar → Scalar → ℝ → ℝ) (b c t r) :=
  L (bar r b) (bar r c) t / r

def micro : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
lemma micro_le : (micro : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
lemma micro_pos : ∀ᶠ r in (micro : Filter ℝ), 0 < r := micro_le self_mem_nhdsWithin

def price (L : Scalar → Scalar → ℝ → ℝ) (b c t : ℝ) :=
  limUnder micro (rate L b c (max t 0))

include h

private lemma rate_interval (b c) {t} (ht : 0 ≤ t) :
    ∀ᶠ r in micro, rate L b c t r ∈ Icc 0 (t * min (max b 0) (max c 0)) := by
  filter_upwards [micro_pos] with r hr
  refine ⟨div_nonneg (h.nn _ _ ht) hr.le, (div_le_iff₀ hr).mpr ?_⟩
  apply (h.ub _ _ ht).trans
  rw [mass_bar hr.le, mass_bar hr.le, mul_assoc, (monotone_mul_right_of_nonneg hr.le).map_min]

lemma rate_lim (b c) {t} (ht : 0 ≤ t) :
    Tendsto (rate L b c t) micro (𝓝 (price L b c t)) := by
  rw [price, max_eq_left ht]
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds
    (micro.map (rate L b c t)) (le_principal_iff.mpr (h.rate_interval b c ht))
  exact tendsto_nhds_limUnder ⟨x, hx⟩

lemma price_interval (b c) {t} (ht : 0 ≤ t) :
    price L b c t ∈ Icc 0 (t * min (max b 0) (max c 0)) :=
  isClosed_Icc.mem_of_tendsto (h.rate_lim _ _ ht) (h.rate_interval _ _ ht)

lemma price_lip (b c b' c') {t} (ht : 0 ≤ t) :
    |price L b c t - price L b' c' t| ≤ t * (|b-b'| + |c-c'|) := by
  apply le_of_tendsto (((h.rate_lim _ _ ht).sub (h.rate_lim _ _ ht)).abs)
  filter_upwards [micro_pos] with r hr
  rw [rate, rate, ← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr,
    mul_assoc, add_mul]
  exact (h.lip _ _ _ _ ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add (dist_bar hr.le _ _) (dist_bar hr.le _ _)) ht)

lemma price_mono (b c) : MonotoneOn (price L b c) (Ici 0) := by
  intro t ht u hu htu
  apply le_of_tendsto_of_tendsto (h.rate_lim _ _ ht) (h.rate_lim _ _ hu)
  filter_upwards [micro_pos] with r hr
  exact div_le_div_of_nonneg_right (h.mono _ _ ht hu htu) hr.le

lemma price_concave (b c) : ConcaveOn ℝ (Ici 0) (price L b c) := by
  refine ⟨convex_Ici _, ?_⟩
  intro t ht u hu x y hx hy hxy
  apply le_of_tendsto_of_tendsto
    (((h.rate_lim _ _ ht).const_mul x).add ((h.rate_lim _ _ hu).const_mul y))
    (h.rate_lim _ _ ((convex_Ici 0) ht hu hx hy hxy))
  filter_upwards [micro_pos] with r hr
  simp only [rate, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right ((h.concave _ _).2 ht hu hx hy hxy) hr.le

private lemma lip_pos (b c) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    |price L b c t - price L b c u| ≤ |t-u| * min (max b 0) (max c 0) := by
  wlog htu : u ≤ t generalizing t u
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this hu ht (le_of_not_ge htu)
  rw [abs_of_nonneg (sub_nonneg.mpr (h.price_mono b c hu ht htu)),
      abs_of_nonneg (sub_nonneg.mpr htu)]
  rcases htu.eq_or_lt with rfl|hlt
  · simp
  have hz := (h.price_interval b c (t := 0) le_rfl).1
  rcases hu.eq_or_lt with rfl|hpos
  · simpa only [sub_zero] using (sub_le_self _ hz).trans (h.price_interval b c ht).2
  rw [mul_comm, ← div_le_iff₀ (sub_pos.mpr hlt)]
  apply ((h.price_concave b c).slope_anti_adjacent (mem_Ici.mpr le_rfl) ht hpos hlt).trans
  rw [sub_zero, div_le_iff₀ hpos, mul_comm]
  exact (sub_le_self _ hz).trans (h.price_interval b c hu).2

lemma price_cont : Continuous (fun x : ℝ × ℝ × ℝ => price L x.1 x.2.1 x.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_dist_tendsto_zero.mpr
  let d (x : ℝ × ℝ × ℝ) := max x.2.2 0
  have hd x : 0 ≤ d x := le_max_right _ _
  have e (x : ℝ × ℝ × ℝ) : price L x.1 x.2.1 x.2.2 = price L x.1 x.2.1 (d x) := by
    rw [price, price, max_eq_left (hd x)]
  let g (x : ℝ × ℝ × ℝ) := d x * (|x.1-y.1| + |x.2.1-y.2.1|) +
    |d x - d y| * min (max y.1 0) (max y.2.1 0)
  apply squeeze_zero (g := g) (fun _ => dist_nonneg)
  · intro x
    dsimp only
    rw [Real.dist_eq, e x, e y]
    exact (abs_sub_le _ _ _).trans (add_le_add (h.price_lip _ _ _ _ (hd x))
      (h.lip_pos _ _ (hd x) (hd y)))
  · have cg : Continuous g := by unfold g d; fun_prop
    rw [← show g y = 0 by simp [g]]
    exact cg.tendsto y

lemma price_short {b c} (hb : 0 ≤ b) (hc : 0 ≤ c)
    {t} (ht : 0 ≤ t) (hs : t ≤ |b-c|) :
    price L b c t = t * min b c := by
  apply tendsto_nhds_unique (h.rate_lim _ _ ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [micro_pos] with r hr
  rw [rate, h.short hb hc hr.le ht hs, mul_div_cancel_right₀ _ hr.ne']

private lemma rate_long {b c} (hb : 0 ≤ b) (hc : 0 ≤ c) {r t}
    (hr : 0 < r) (ht : 0 ≤ t) (hs : Real.exp r * (c+b) ≤ t) :
    rate L b c t r = (Real.exp r - Real.exp 0) / (r-0) * (b*c) := by
  rw [rate, h.long _ _ ht, interact_one, τ_bar, τ_bar, max_eq_left hb, max_eq_left hc]
  · have e : (fun a => Real.exp a * (Ioc 0 r).indicator (fun _ => c) a *
        (Ioc 0 r).indicator (fun _ => b) a) =
        (Ioc 0 r).indicator (fun a => Real.exp a * (b*c)) := by
      ext a
      by_cases ha : a ∈ Ioc 0 r <;> simp [ha]
      ring
    rw [e, integral_indicator measurableSet_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable _ _)]
    ring
  · intro a x
    rw [τ_bar, τ_bar, max_eq_left hb, max_eq_left hc]
    by_cases ha : a ∈ Ioc 0 r
    · by_cases hx : x ∈ Ioc 0 r
      · rw [indicator_of_mem ha, indicator_of_mem hx]
        exact fun _ _ => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha.2)
          (add_nonneg hc hb)).trans hs
      · simp [hx]
    · simp [ha]

lemma price_long {b c} (hb : 0 ≤ b) (hc : 0 ≤ c) {t} (hs : b+c ≤ t) :
    price L b c t = b*c := by
  have ct : Continuous (price L b c) := by
    have hp := h.price_cont.comp (show Continuous (fun x : ℝ => (b,c,x)) by fun_prop)
    exact hp
  apply tendsto_nhds_unique ((ct.tendsto t).mono_left
    (nhdsWithin_le_nhds (s := Ioi t)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  have hu' := (add_nonneg hb hc).trans (hs.trans hu.le)
  symm
  apply tendsto_nhds_unique (h.rate_lim _ _ hu')
  have hlim := ((Real.hasDerivAt_exp 0).tendsto_slope.mono_left
    (micro_le.trans (nhdsGT_le_nhdsNE _))).mul_const (b*c)
  rw [Real.exp_zero, one_mul, slope_fun_def_field] at hlim
  refine hlim.congr' ?_
  have lt : Real.exp 0 * (c+b) < u := by simpa [add_comm] using hs.trans_lt hu
  have ev := (((Real.continuous_exp.tendsto 0).mul_const (c+b)).mono_left
    (micro_le.trans nhdsWithin_le_nhds)).eventually (gt_mem_nhds lt)
  filter_upwards [micro_pos, ev] with r hr hr'
  exact (h.rate_long hb hc hr hu' (le_of_lt hr')).symm

lemma price_slope {b c} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Tendsto (fun t => price L b c t / t) (𝓝[>] 0) (𝓝 (min b c)) := by
  by_cases he : b = c
  · subst c
    rw [min_self, tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 := h.price_lip b b (b+t) b ht.le
    rw [h.price_short (add_nonneg hb ht.le) hb ht.le
        (by rw [add_sub_cancel_left, abs_of_pos ht]),
      min_eq_right (le_add_of_nonneg_right ht.le), sub_self, abs_zero, add_zero,
      abs_sub_comm b, add_sub_cancel_left, abs_of_pos ht] at h1
    rw [Real.dist_eq, div_sub' ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact h1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr he))] with t ht
    rw [h.price_short hb hc ht.1.le ht.2, mul_div_cancel_left₀ _ ht.1.ne']

lemma price_interval' {b c} (hb : 0 ≤ b) (hc : 0 ≤ c) {t} (ht : 0 ≤ t) :
    price L b c t ∈ Icc 0 (t * min b c) := by
  simpa only [max_eq_left hb, max_eq_left hc] using h.price_interval b c ht

lemma price_ramp {b c} (hb : 0 ≤ b) (hc : 0 ≤ c) : Ramp b c (price L b c) where
  mono := h.price_mono _ _
  concave := h.price_concave _ _
  slope := h.price_slope hb hc
  short := h.price_short hb hc
  long := h.price_long hb hc
  zero hz t ht := by
    have hm : min b c = 0 := by
      rcases mul_eq_zero.mp hz with rfl|rfl
      · exact min_eq_left hc
      · exact min_eq_right hb
    have hi := h.price_interval' hb hc ht
    simpa [hm] using hi

end Tariff
end OAI.NumberTheory.Langlands.FundamentalCurve.Band
