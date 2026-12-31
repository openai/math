module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut

/-!
# Raising a center fee tends to strip mass
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator _root_.MeasureTheory Filter Topology Set

section ramp

variable {g : Plane → ℝ}

private lemma maj (hg : Continuous g) {c : ℝ} (hc : c < g 0) (M : ℝ) :
    Integrable ({z | g z ≤ c}.indicator fun _ => M) (Λ Plane) := by
  have h := isClosed_le hg (continuous_const (y := c))
  rw [integrable_indicator_iff h.measurableSet]
  exact integrableOn_const (Λ_lt_top (by rw [h.closure_eq]; exact hc.not_ge)).ne

/-- Local finiteness suffices for bounded excesses supported away from the origin. -/
public theorem integrable_excess (hg : Continuous g) {c : ℝ} (hc : c < g 0)
    (hb : ∃ m, ∀ z, m ≤ g z) :
    Integrable (fun z => max (c - g z) 0) (Λ Plane) := by
  obtain ⟨m, hm⟩ := hb
  apply (maj hg hc (max (c-m) 0)).mono'
    (by have : Continuous (fun z => max (c - g z) 0) := by fun_prop
        exact this.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  by_cases h : g z ≤ c
  · rw [indicator_of_mem] <;> try exact h
    gcongr; apply hm
  · rw [indicator_of_notMem] <;> try exact h
    exact max_le (sub_nonpos.mpr (not_le.mp h).le) le_rfl

private lemma ramp (hg : Continuous g) (hp : 0 < g 0)
    (ha : ∀ᵐ z ∂(Λ Plane), g z ≠ 0) (hb : ∃ m, ∀ z, m ≤ g z) (c d : ℝ) :
    Tendsto
      (fun S => (∫ z, max (c - S * g z) 0 ∂(Λ Plane))
        - ∫ z, max (d - S * g z) 0 ∂(Λ Plane))
      atTop (𝓝 ((c-d) * (Λ Plane).real {z | g z < 0})) := by
  let f S r z := max (r - S * g z) 0
  let s := {z | g z < 0}
  have large (a b : ℝ) (h : 0 < b) : ∀ᶠ S in atTop, a < S * b :=
    (eventually_gt_atTop (a/b)).mono fun _ => (div_lt_iff₀ h).mp
  have integr (r : ℝ) : ∀ᶠ S in atTop, Integrable (f S r) (Λ Plane) := by
    obtain ⟨m,hm⟩ := hb
    filter_upwards [large r _ hp, eventually_ge_atTop 0] with S h hs
    exact integrable_excess (continuous_const.mul hg) h
      ⟨_, fun z => mul_le_mul_of_nonneg_left (hm z) hs⟩
  rw [mul_comm (c-d), ← smul_eq_mul, ← integral_indicator_const
    _ (show MeasurableSet s from (isOpen_lt hg continuous_const).measurableSet)]
  suffices Tendsto (fun S => ∫ z, f S c z - f S d z ∂(Λ Plane))
      atTop (𝓝 (∫ z, s.indicator (fun _ => c-d) z ∂(Λ Plane))) from
    this.congr' (by
      filter_upwards [integr c, integr d] with S hc hd
      exact integral_sub hc hd)
  obtain ⟨m,hm,hm'⟩ := exists_between hp
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ (maj hg hm' |c-d|) ?_
  · filter_upwards [integr c, integr d] with S hc hd
    exact (hc.sub hd).aestronglyMeasurable
  · filter_upwards [large c _ hm, large d _ hm, eventually_ge_atTop 0] with S hc hd hs
    filter_upwards with z
    rw [Real.norm_eq_abs]
    by_cases h : g z ≤ m
    · rw [indicator_of_mem] <;> try exact h
      exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
    · have e := mul_le_mul_of_nonneg_left (not_le.mp h).le hs
      rw [indicator_of_notMem] <;> try exact h
      simp [f, max_eq_right (sub_nonpos.mpr (hc.le.trans e)),
        max_eq_right (sub_nonpos.mpr (hd.le.trans e))]
  · filter_upwards [ha] with z hz
    apply tendsto_const_nhds.congr'
    rcases hz.lt_or_gt with h|h
    · rw [indicator_of_mem] <;> try exact h
      filter_upwards [large (-c) _ (neg_pos.mpr h), large (-d) _ (neg_pos.mpr h)]
        with S hc hd
      unfold f
      rw [max_eq_left, max_eq_left] <;> linarith
    · rw [indicator_of_notMem (show z ∉ s from h.asymm)]
      filter_upwards [large c _ h, large d _ h] with S hc hd
      unfold f
      rw [max_eq_right, max_eq_right] <;> linarith

end ramp

/-- Horizontal boundaries are negligible. -/
public theorem strip_ae (y : ℝ) : ∀ᵐ z ∂(Λ Plane), z.im ≠ y := by
  rw [ae_Λ, ae_iff]
  simp only [not_not, ne_eq]
  simpa using volume_inner_eq (b := y) (.inl Complex.I_ne_zero)

@[expose] public def wedge (a A d S B : ℝ) : ℝ :=
  ∫ z, max ((B - d) - S * max (a - z.im) (z.im - A)) 0 ∂(Λ Plane)

public theorem tendsto_wedge {a A : ℝ} (hs : 0 < a ∨ A < 0) (d B : ℝ) :
    Tendsto (fun S => wedge a A d S B - wedge a A d S d)
      atTop (𝓝 ((B-d) * (Λ Plane).real {z | z.im ∈ Ioo a A})) := by
  have hb (z : Plane) : (a-A)/2 ≤ max (a-z.im) (z.im-A) := by
    linarith [le_max_left (a-z.im) (z.im-A), le_max_right (a-z.im) (z.im-A)]
  have h : ∀ᵐ z ∂(Λ Plane), max (a-z.im) (z.im-A) ≠ 0 := by
    filter_upwards [strip_ae a, strip_ae A] with z ha hA
    rcases max_choice (a-z.im) (z.im-A) with e|e
    · rw [e]; exact sub_ne_zero.mpr ha.symm
    · rw [e]; exact sub_ne_zero.mpr hA
  simpa [wedge, max_lt_iff, mem_Ioo] using
    (ramp (by fun_prop) (by simpa [lt_max_iff]) h ⟨_,hb⟩ (B-d) (d-d))

public theorem centerIncrement_eq_wedge {r : Port} {t a A d S : ℝ} (hS : 0 ≤ S)
    (h : (r.row = t-S ∧ r.bRow = d+S*a ∧ r.power = t+S ∧ r.bPower = d-S*A) ∨
      (r.power = t-S ∧ r.bPower = d+S*a ∧ r.row = t+S ∧ r.bRow = d-S*A))
    (B : ℝ) :
    centerIncrement r t B = wedge a A d S B := by
  apply integral_congr_ae
  filter_upwards with z
  congr 1
  rw [mul_max_of_nonneg _ _ hS, sub_sup, sub_sup]
  rcases h with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2,h3,h4]; congr 1 <;> ring
  · rw [h1,h2,h3,h4,min_comm]; congr 1 <;> ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
