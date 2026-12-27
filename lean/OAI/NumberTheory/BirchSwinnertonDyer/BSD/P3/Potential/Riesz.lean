module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Decomposition


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential


namespace Local

section

variable (f : ℂ → EReal) (z : ℂ) (x y : ℝ)

/-- Slope of the circle mean between radii x and y, parametrized
by log radius. `increment` simply subtracts zero if the center is
singular. -/
def secSlope : ℝ :=
  (increment f z y - increment f z x) / log (y / x)

private def q (a : ℂ) :=
  (profile f z y a - profile f z x a) / log (y / x)

end

variable {f : ℂ → EReal} {z : ℂ} {x y R C : ℝ} {μ : Measure ℂ}

private lemma Jensen.secSlope_eq (h : Jensen f z μ R C)
    (hx : 0 < x) (hy : x < y) (hy' : y < R) :
    IntegrableOn (q f z x y) (closedBall z R) μ ∧
    secSlope f z x y = ∫ a in closedBall z R, q f z x y a ∂μ := by
  obtain ⟨hi,e⟩ := h.eqn hx (hy.trans hy')
  obtain ⟨hi',e'⟩ := h.eqn (hx.trans hy) hy'
  refine ⟨(hi'.integrable.sub hi).div_const _, ?_⟩
  simp only [secSlope, e, e', q]
  rw [integral_div, integral_sub hi' hi, add_sub_add_right_eq_sub]

private lemma q_range (f : ℂ → EReal) (z a : ℂ) (hx : 0 < x) (hy : x < y) :
    q f z x y a ∈ Icc (0 : ℝ) 1 ∧
    (dist a z ≤ x → q f z x y a = 1) ∧ (y ≤ dist a z → q f z x y a = 0) := by
  have hp := hx.trans hy
  simp only [q, profile, Log.Kernel.avg, sub_sub_sub_cancel_right,
    log_div hp.ne' hx.ne']
  have hl : 0 < log y - log x := sub_pos.mpr (log_lt_log hx hy)
  rcases le_or_gt (dist a z) x with h|h
  · simp [max_eq_right h, max_eq_right (h.trans hy.le), div_self hl.ne', h.trans_lt hy]
  rcases le_or_gt y (dist a z) with h'|h'
  · simp [max_eq_left h.le, max_eq_left h', h]
  rw [max_eq_right h'.le, max_eq_left h.le]
  simp only [h.not_ge, h'.not_ge, IsEmpty.forall_iff, and_self, and_true]
  exact ⟨div_nonneg (sub_nonneg.mpr (log_lt_log (hx.trans h) h').le) hl.le,
    (div_le_one hl).mpr (sub_le_sub_left (log_lt_log hx h).le _)⟩

private lemma mass_eq {t : Set ℂ} (ht : MeasurableSet t) (h : t ⊆ closedBall z R) :
    μ.real t = ∫ a in closedBall z R, t.indicator (fun _ ↦ (1:ℝ)) a ∂μ := by
  rw [integral_indicator ht, Measure.restrict_restrict ht, inter_eq_self_of_subset_left h,
    setIntegral_const, smul_eq_mul, mul_one]

namespace Riesz

variable {s : Set ℂ}

lemma secSlope_bounds (hf : Riesz f s μ)
    (hx : 0 < x) (hy : x < y) (hs : closedBall z y ⊆ s) :
    μ.real (closedBall z x) ≤ secSlope f z x y ∧ secSlope f z x y ≤ μ.real (ball z y) := by
  obtain ⟨R,hR,C,h⟩ := hf.jensen (hx.trans hy).le hs
  have : IsFiniteMeasure (μ.restrict (closedBall z R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.finite⟩
  obtain ⟨hi,e⟩ := h.secSlope_eq hx hy hR
  rw [mass_eq measurableSet_closedBall (closedBall_subset_closedBall (hy.trans hR).le),
    mass_eq measurableSet_ball ((ball_subset_ball hR.le).trans ball_subset_closedBall), e]
  constructor
  · refine integral_mono ((integrable_const _).indicator measurableSet_closedBall) hi fun a ↦ ?_
    obtain ⟨⟨hl,-⟩,he,-⟩ := q_range f z a hx hy
    by_cases ha : a ∈ closedBall z x
    · rw [indicator_of_mem ha, he ha]
    rwa [indicator_of_notMem ha]
  · refine integral_mono hi ((integrable_const _).indicator measurableSet_ball) fun a ↦ ?_
    obtain ⟨⟨-,hu⟩,-,he⟩ := q_range f z a hx hy
    by_cases ha : a ∈ ball z y
    · rwa [indicator_of_mem ha]
    rw [indicator_of_notMem ha, he (le_of_not_gt ha)]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ} {r : ℝ}

private lemma slope_limit (hf : Riesz f s μ) (hr : 0 ≤ r) (hs : closedBall z r ⊆ s)
    (hb : ∀ c > r, ∀ᶠ i in l, b i < c) (hle : ∀ᶠ i in l, 0 < a i ∧ a i < b i)
    {t : Set ℂ} (ht : MeasurableSet t) (hsub : t ⊆ closedBall z r)
    (hone : ∀ w ∈ t, ∀ᶠ i in l, dist w z ≤ a i)
    (hzero : ∀ w ∉ t, ∀ᶠ i in l, b i ≤ dist w z) :
    Tendsto (fun i ↦ secSlope f z (a i) (b i)) l (𝓝 (μ.real t)) := by
  obtain ⟨R,hR,C,h⟩ := hf.jensen hr hs
  have : IsFiniteMeasure (μ.restrict (closedBall z R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.finite⟩
  have e := (hle.and (hb R hR)).mono fun _ hi ↦ h.secSlope_eq hi.1.1 hi.1.2 hi.2
  rw [mass_eq ht (hsub.trans (closedBall_subset_closedBall hR.le))]
  refine (tendsto_integral_filter_of_dominated_convergence _
      (e.mono fun _ hi ↦ hi.1.integrable.1) ?_ (integrable_const 1) ?_).congr'
    (e.mono fun _ hi ↦ hi.2.symm)
  · filter_upwards [hle] with i hi
    refine Eventually.of_forall fun w ↦ ?_
    have hq := (q_range f z w hi.1 hi.2).1
    simpa [abs_of_nonneg hq.1] using hq.2
  · refine Eventually.of_forall fun w ↦ tendsto_const_nhds.congr' ?_
    by_cases hw : w ∈ t
    · filter_upwards [hone w hw, hle] with i hi hle'
      rw [indicator_of_mem hw, (q_range f z w hle'.1 hle'.2).2.1 hi]
    · filter_upwards [hzero w hw, hle] with i hi hle'
      rw [indicator_of_notMem hw, (q_range f z w hle'.1 hle'.2).2.2 hi]

lemma slope_left (hf : Riesz f s μ) (hr : 0 < r) (hs : closedBall z r ⊆ s)
    (ha : Tendsto a l (𝓝 r)) (hle : ∀ᶠ i in l, a i < b i ∧ b i ≤ r) :
    Tendsto (fun i ↦ secSlope f z (a i) (b i)) l (𝓝 (μ.real (ball z r))) := by
  refine hf.slope_limit hr.le hs (fun _ hc ↦ hle.mono fun _ hi ↦ hi.2.trans_lt hc) ?_
    measurableSet_ball ball_subset_closedBall
    (fun _ hw ↦ ha.eventually (le_mem_nhds hw))
    (fun _ hw ↦ hle.mono fun _ hi ↦ hi.2.trans (le_of_not_gt hw))
  exact (ha.eventually (lt_mem_nhds hr)).and (hle.mono fun _ hi ↦ hi.1)

lemma slope_right (hf : Riesz f s μ) (hr : 0 ≤ r) (hs : closedBall z r ⊆ s)
    (hb : Tendsto b l (𝓝 r)) (hle : ∀ᶠ i in l, r ≤ a i ∧ 0 < a i ∧ a i < b i) :
    Tendsto (fun i ↦ secSlope f z (a i) (b i)) l (𝓝 (μ.real (closedBall z r))) :=
  hf.slope_limit hr hs (fun _ hc ↦ hb.eventually (gt_mem_nhds hc))
    (hle.mono fun _ hi ↦ hi.2) measurableSet_closedBall (Subset.refl _)
    (fun _ hw ↦ hle.mono fun _ hi ↦ (mem_closedBall.mp hw).trans hi.1)
    (fun _ hw ↦ hb.eventually (ge_mem_nhds (lt_of_not_ge hw)))

private lemma secSlope_exp (f : ℂ → EReal) (z : ℂ) (x y : ℝ) :
    secSlope f z (exp x) (exp y) = slope (fun t ↦ increment f z (exp t)) x y := by
  rw [secSlope, ← exp_sub, log_exp, slope_def_field]

lemma deriv_left (hf : Riesz f s μ) (hs : closedBall z (exp x) ⊆ s) :
    HasDerivWithinAt (fun t ↦ increment f z (exp t)) (μ.real (ball z (exp x))) (Iio x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine (hf.slope_left (b := fun _ ↦ exp x) (exp_pos _) hs
    (continuous_exp.continuousWithinAt) ?_).congr (fun i ↦ (secSlope_exp ..).trans (slope_comm ..))
  filter_upwards [self_mem_nhdsWithin] with i hi using ⟨exp_lt_exp.mpr hi, le_rfl⟩

lemma deriv_right (hf : Riesz f s μ) (hs : closedBall z (exp x) ⊆ s) :
    HasDerivWithinAt (fun t ↦ increment f z (exp t)) (μ.real (closedBall z (exp x))) (Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine (hf.slope_right (a := fun _ ↦ exp x) (exp_pos _).le hs
    (continuous_exp.continuousWithinAt) ?_).congr (fun i ↦ secSlope_exp ..)
  filter_upwards [self_mem_nhdsWithin] with i hi using ⟨le_rfl, exp_pos _, exp_lt_exp.mpr hi⟩

lemma continuousAt_increment (hf : Riesz f s μ) (hr : 0 < r) (hs : closedBall z r ⊆ s) :
    ContinuousAt (increment f z) r := by
  rw [← exp_log hr] at hs
  have hc := continuousAt_iff_continuous_left'_right'.mpr
    ⟨(hf.deriv_left hs).continuousWithinAt, (hf.deriv_right hs).continuousWithinAt⟩
  refine (hc.comp (continuousAt_log hr.ne')).congr ?_
  filter_upwards [lt_mem_nhds hr] with t ht
  simp [exp_log ht]

lemma increment_bounds (hf : Riesz f s μ)
    (hx : 0 < x) (hy : x ≤ y) (hs : closedBall z y ⊆ s) :
    μ.real (closedBall z x) * log (y / x) ≤ increment f z y - increment f z x ∧
    increment f z y - increment f z x ≤ μ.real (ball z y) * log (y / x) := by
  rcases hy.eq_or_lt with rfl|hy'
  · simp [hx.ne']
  have hp := log_pos ((one_lt_div hx).mpr hy')
  rw [← le_div_iff₀ hp, ← div_le_iff₀ hp]
  exact hf.secSlope_bounds hx hy' hs

lemma atom_finite (hf : Riesz f s μ) (hz : z ∈ s) : μ {z} < ∞ :=
  hf.finite isCompact_singleton (singleton_subset_iff.mpr hz)

lemma tendsto_ball_right (hf : Riesz f s μ) (hr : 0 ≤ r) (hs : closedBall z r ⊆ s) :
    Tendsto (fun δ ↦ μ (closedBall z (δ + r))) (𝓝[>] 0) (𝓝 (μ (closedBall z r))) := by
  have hc := isCompact_closedBall z r
  obtain ⟨R,hR,hR'⟩ := hc.exists_cthickening_subset_open hf.isOpen hs
  refine ((tendsto_measure_cthickening_of_isClosed ⟨R,hR,(hf.finite hc.cthickening hR').ne⟩
    hc.isClosed).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [cthickening_closedBall (le_of_lt hδ) hr]

lemma tends_to_atom (hf : Riesz f s μ) (hz : z ∈ s) :
    Tendsto (fun t ↦ μ.real (closedBall z (exp t))) atBot (𝓝 (μ.real {z})) := by
  have h : Tendsto (fun r ↦ μ (closedBall z r)) (𝓝[>] 0) (𝓝 (μ {z})) := by
    simpa using hf.tendsto_ball_right (z := z) (le_refl 0) (by simpa)
  exact (ENNReal.tendsto_toReal (hf.atom_finite hz).ne).comp (h.comp tendsto_exp_atBot_nhdsGT)

end Riesz
end Local

namespace Subharmonic.Impl

variable {f : ℂ → EReal} {z : ℂ} {r : ℝ}

lemma continuousAt_increment (hf : Subharmonic f) (hz : f z ≠ ⊥) (hr : 0 < r) :
    ContinuousAt (increment f z) r :=
  (hf.riesz_univ ⟨_,hz⟩).continuousAt_increment hr (subset_univ _)

lemma increment_bounds (hf : Subharmonic f) (hz : f z ≠ ⊥)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (riesz f).real (closedBall z r) * log (R / r) ≤ increment f z R - increment f z r ∧
    increment f z R - increment f z r ≤ (riesz f).real (closedBall z R) * log (R / r) := by
  have h := hf.riesz_univ ⟨_,hz⟩
  obtain ⟨hl,hu⟩ := h.increment_bounds (z := z) hr hR (subset_univ _)
  exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right
    (measureReal_mono ball_subset_closedBall
      (h.finite (isCompact_closedBall ..) (subset_univ _)).ne)
    (log_nonneg ((one_le_div hr).mpr hR)))⟩

end Subharmonic.Impl

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
