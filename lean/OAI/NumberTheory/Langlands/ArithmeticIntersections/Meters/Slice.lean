module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SlopeMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Reading a planar frequency shell in log and slope coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter MeasureTheory Set Real Measurements
open scoped ENNReal Topology

/-- Both signs. Uses half-open log interval `(a,b]`. -/
def radial (a b : ℝ) : Set ℝ :=
  (abs ⁻¹' Ico (exp (-b)) (exp (-a)))

def strip (a b : ℝ) : Measure Plane :=
  (Λ Plane).restrict (Complex.re ⁻¹' radial a b)

/-- Inner shell integral after fixing slope. -/
def radialRead (a b : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ u in Ioc a b, ENNReal.ofReal (exp u) * f (exp (-u))) +
  (∫⁻ u in Ioc a b, ENNReal.ofReal (exp u) * f (-exp (-u)))

/-- Inner shell integral at slope y. -/
def slice (a b : ℝ) (f : Plane → ℝ≥0∞) (y : ℝ) :=
  radialRead a b fun r => f ⟨r, y*r⟩

lemma measurable_radial {a b : ℝ} : MeasurableSet (radial a b) :=
  measurableSet_Ico.preimage (by fun_prop)

private theorem aux_density (ν : ℝ → ℝ) (h : Measurable ν)
    (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in s, f x ∂(volume.withDensity fun x => ENNReal.ofReal (ν x))) =
    ∫⁻ x in s, ENNReal.ofReal (ν x) * f x := by
  rw [restrict_withDensity hs, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    h.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

private lemma change_radial (a b : ℝ) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hi : Function.Injective g)
    (hv : ∀ x, |g x| = exp (-x)) (hv' : ∀ x, |g' x| = exp (-x)) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in g '' Ioc a b, ENNReal.ofReal (1 / x^2) * f x) =
      (∫⁻ u in Ioc a b, ENNReal.ofReal (exp u) * f (g u)) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
    (fun x _ => (hg x).hasDerivWithinAt) hi.injOn]
  congr 1; funext x
  rw [← mul_assoc, hv', ← ENNReal.ofReal_mul (exp_pos _).le,
    ← sq_abs, hv, exp_neg]
  congr 2
  field_simp

lemma strip_real (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in radial a b, f r ∂(Λ ℝ)) = radialRead a b f := by
  let g : ℝ → ℝ := fun x => exp (-x)
  have hg : ∀ x, HasDerivAt g (exp (-x) * -1) x :=
    fun x => (hasDerivAt_id' x).neg.exp
  have hi : Function.Injective g := exp_injective.comp neg_injective
  have hv : ∀ x, |g x| = exp (-x) := by simp [g]
  have hd : ∀ x, |exp (-x) * -1| = exp (-x) := by simp
  let s := g '' Ioc a b
  let t := (fun x => -g x) '' Ioc a b
  have hdj : Disjoint t s := by
    rw [disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩
    exact (show -g x < g y from (neg_neg_of_pos (exp_pos _)).trans (exp_pos _)).ne' hy
  have hs : s = Ico (exp (-b)) (exp (-a)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨exp_le_exp.mpr (neg_le_neg hx.2), exp_lt_exp.mpr (neg_lt_neg hx.1)⟩
    · intro hy
      have hy' := (exp_pos _).trans_le hy.1
      exact ⟨-log y, ⟨by linarith [(log_lt_iff_lt_exp hy').mpr hy.2],
        neg_le.mp ((le_log_iff_exp_le hy').mpr hy.1)⟩, by simp [g, exp_log hy']⟩
  have he : radial a b = t ∪ s := by
    unfold radial; rw [← hs]
    ext y; change |y| ∈ s ↔ _
    constructor
    · intro h
      rcases abs_choice y with h'|h'
      · exact .inr (h' ▸ h)
      · obtain ⟨x, hx, eq⟩ := h
        exact .inl ⟨x, hx, by simp only [eq, h', neg_neg]⟩
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
      · exact ⟨x, hx, by rw [abs_neg, hv]⟩
      · exact ⟨x, hx, by rw [hv]⟩
  have hms : MeasurableSet s := hs.symm ▸ measurableSet_Ico
  rw [Λ_real, aux_density _ (by fun_prop) _ measurable_radial, he,
    lintegral_union hms hdj, add_comm, change_radial a b hg hi hv hd,
    change_radial a b (g := fun x => -g x) (fun x => (hg x).neg) (neg_injective.comp hi)
      (fun x => (abs_neg _).trans (hv x)) (fun x => (abs_neg _).trans (hd x))]
  rfl

private lemma flip (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Iio 0, f y ∂slopeMeasure) = ∫⁻ y in Ioi 0, f (-y) ∂slopeMeasure := by
  have hi : Neg.neg '' Ioi (0:ℝ) = Iio 0 := by simp
  rw [slopeMeasure, aux_density _ (by fun_prop) _ measurableSet_Iio,
    aux_density _ (by fun_prop) _ measurableSet_Ioi, ← hi,
    lintegral_image_eq_lintegral_abs_deriv_mul (f := Neg.neg) measurableSet_Ioi
      (fun x _ => (hasDerivAt_id' x).neg.hasDerivWithinAt) neg_injective.injOn]
  simp

lemma slope_pair {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f slopeMeasure) :
    (∫⁻ y, f y ∂slopeMeasure) =
      ∫⁻ y in Ioi 0, f y + f (-y) ∂slopeMeasure := by
  have hd : Disjoint (Ici (0:ℝ)) (Iio 0) := by simp
  rw [lintegral_add_left' hf.restrict, ← flip,
    ← setLIntegral_congr (Ioi_ae_eq_Ici (μ := slopeMeasure) (a := 0)).symm,
    ← lintegral_union measurableSet_Iio hd]
  simp

lemma slice_read {a b : ℝ} {f : Plane → ℝ≥0∞}
    (hf : AEMeasurable f (strip a b)) :
    (∫⁻ z, f z ∂(strip a b)) =
    ∫⁻ y in Ioi 0, slice a b f y + slice a b f (-y) ∂slopeMeasure := by
  let g : ℝ × ℝ → Plane := fun w => ⟨w.2, w.1 * w.2⟩
  have hg : Measurable g := by
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_snd.prodMk (measurable_fst.mul measurable_snd))
  have he : strip a b = Measure.map g (slopeMeasure.prod ((Λ ℝ).restrict (radial a b))) := by
    rw [strip, ← map_slopeMeasure_prod_Λ_swap,
      Measure.restrict_map hg (measurable_radial.preimage (by fun_prop))]
    have he : g ⁻¹' (Complex.re ⁻¹' radial a b) = univ ×ˢ radial a b := by
      ext; simp [g]
    rw [he, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [he] at hf ⊢
  have hc := hf.comp_measurable hg

  rw [lintegral_map' hf hg.aemeasurable]
  change (∫⁻ w, (f ∘ g) w ∂_) = _
  rw [lintegral_prod _ hc, slope_pair hc.lintegral_prod_right']
  congr 1; funext y
  rw [strip_real, strip_real]; rfl

/-- Relative factor in the derivative kernel. -/
def kappa (y : ℝ) : ℝ := 1 / sqrt (1 + y^2)^3

@[simp] lemma kappa_zero : kappa 0 = 1 := by simp [kappa]

@[fun_prop] lemma continuous_kappa : Continuous kappa := by unfold kappa; fun_prop (disch := intros; positivity)

lemma kappa_antitone : AntitoneOn kappa (Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  unfold kappa; gcongr

lemma slope_density (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioi 0, f y ∂slopeMeasure) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (kappa y / 2) * f y := by
  rw [slopeMeasure, aux_density _ (by fun_prop) _ measurableSet_Ioi]
  simp only [kappa, div_div, mul_comm _ (2:ℝ)]

lemma slope_Ioi : slopeMeasure (Ioi 0) = ENNReal.ofReal (1/2) := by
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    slopeMeasure_Iic, measure_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

lemma kappa_pos (y : ℝ) : 0 < kappa y := by unfold kappa; positivity

lemma slope_moment :
    (∫⁻ y in Ioi 0, ENNReal.ofReal y ∂slopeMeasure) = ENNReal.ofReal (1/2) := by
  let f : ℝ → ℝ := fun x => -(1/2) / sqrt (1 + x^2)
  have hd (x : ℝ) : HasDerivAt f (kappa x / 2 * x) x := by
    convert! (hasDerivAt_const _ (-(1/2):ℝ)).div
      ((((hasDerivAt_id' x).pow 2).const_add 1).sqrt (by simp only [Pi.pow_apply]; positivity)) (by simp only [Pi.pow_apply]; positivity) using 1
    norm_num [kappa]; field_simp
  have hd' := (hd 0).continuousAt.continuousWithinAt (s := Ici 0)
  have ht : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))))
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ kappa x / 2 * x :=
    fun x hx => mul_nonneg (by have := kappa_pos x; positivity) (le_of_lt hx)
  have hi := integrableOn_Ioi_deriv_of_nonneg hd' (fun x _ => hd x) hn ht
  rw [slope_density]
  simp only [← ENNReal.ofReal_mul (div_nonneg (kappa_pos _).le (by norm_num : (0:ℝ) ≤ 2))]
  rw [← ofReal_integral_eq_lintegral_ofReal hi,
    integral_Ioi_of_hasDerivAt_of_nonneg hd' (fun x _ => hd x) hn ht]
  · norm_num [f]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hn x hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
