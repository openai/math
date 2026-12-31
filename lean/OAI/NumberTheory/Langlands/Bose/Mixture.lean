module

public import OAI.NumberTheory.Langlands.Bose.Rate
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import all OAI.NumberTheory.Langlands.Bose.Nu

/-! # Bose scale mixtures: monotonicity, convergence and dilation -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open MeasureTheory.Langlands Probability.Langlands

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace
open ProbabilityTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

public theorem mixMeasure_def (w) :
    mixMeasure E w =
      mapOrZero (fun x : ℝ × E => x.1⁻¹ • x.2)
        (((volume.restrict (Ioi 0)).withDensity fun s => ENNReal.ofReal (w s)).prod
          (stdGaussianOrZero E)) := by
  unfold mixMeasure
  rfl

public theorem mixMeasure_eq_map [BorelSpace E] (w) :
    mixMeasure E w =
      Measure.map (fun x : ℝ × E => x.1⁻¹ • x.2)
        (((volume.restrict (Ioi 0)).withDensity fun s => ENNReal.ofReal (w s)).prod
          (stdGaussian E)) := by
  rw [mixMeasure, stdGaussianOrZero_eq, mapOrZero_eq_map (by fun_prop)]

public theorem nu_eq [Nontrivial E] (b : ℝ) :
    nu E b = mixMeasure E (fun s => mixRate (b*s)) := by unfold nu; exact ite_eq_left (by infer_instance)

public theorem nu_of_subsingleton [Subsingleton E] (b : ℝ) : nu E b = 0 :=
  ite_eq_right (not_nontrivial E)


variable [BorelSpace E]

public theorem mixMeasure_mono' {w v : ℝ → ℝ}
    (h : ∀ s : ℝ, 0 < s → ENNReal.ofReal (w s) ≤ ENNReal.ofReal (v s)) :
    mixMeasure E w ≤ mixMeasure E v := by
  rw [mixMeasure_eq_map, mixMeasure_eq_map]
  refine Measure.map_mono (Measure.prod_mono (withDensity_mono ?_) le_rfl) (by fun_prop)
  exact (ae_restrict_mem measurableSet_Ioi).mono h

public theorem mixMeasure_mono {w v : ℝ → ℝ} (h : ∀ s : ℝ, 0 < s → w s ≤ v s) :
    mixMeasure E w ≤ mixMeasure E v :=
  mixMeasure_mono' (fun s hs => ENNReal.ofReal_le_ofReal (h s hs))

public theorem nu_mono : Monotone (nu E) := by
  intro b c h
  cases subsingleton_or_nontrivial E
  · rw [nu_of_subsingleton, nu_of_subsingleton]
  rw [nu_eq, nu_eq]
  exact mixMeasure_mono fun s hs => mixRate_mono (mul_le_mul_of_nonneg_right h hs.le)

public theorem lintegral_mixMeasure {w : ℝ → ℝ} (hw : Measurable w)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂mixMeasure E w = ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (w s) *
      ∫⁻ z, f (s⁻¹ • z) ∂stdGaussian E := by
  rw [mixMeasure_eq_map, lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rfl

private abbrev joint : Measure (ℝ × E) := (volume.restrict (Ioi 0)).prod (stdGaussianOrZero E)
private abbrev wt (f : E → ℝ) (w : ℝ → ℝ) (x : ℝ × E) :=
  max (w x.1) 0 * f (x.1⁻¹ • x.2)

private theorem wt_integral {w} (hw : Measurable w) {f : E → ℝ}
    (hf : Integrable f (mixMeasure E w)) :
    Integrable (wt f w) joint ∧ (∫ z, f z ∂mixMeasure E w) = ∫ x, wt f w x ∂joint := by
  rw [joint, stdGaussianOrZero_eq]
  have hm : Measurable (fun x : ℝ × E => x.1⁻¹ • x.2) := by fun_prop
  rw [mixMeasure_eq_map, prod_withDensity_left (by fun_prop)] at hf ⊢
  have h := hf.comp_aemeasurable hm.aemeasurable
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h
  rw [integral_map hm.aemeasurable hf.1,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul, Function.comp_apply] at h ⊢
  exact ⟨h, trivial⟩

public theorem tendsto_mixMeasure {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → ℝ → ℝ} {v W : ℝ → ℝ}
    (hw : ∀ i, Measurable (w i)) (hv : Measurable v) (hW : Measurable W)
    (hew : ∀ᶠ i in l, ∀ s : ℝ, 0 < s → w i s ≤ W s)
    (hev : ∀ s : ℝ, 0 < s → v s ≤ W s)
    (ht : ∀ s : ℝ, 0 < s → Tendsto (fun i => w i s) l (𝓝 (v s)))
    {f : E → ℝ} (hf : Integrable f (mixMeasure E W)) :
    Tendsto (fun i => ∫ z, f z ∂mixMeasure E (w i)) l
      (𝓝 (∫ z, f z ∂mixMeasure E v)) := by
  have pos : ∀ᵐ x : ℝ × E ∂joint, 0 < x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hfw i hi := wt_integral (hw i) (hf.mono_measure (mixMeasure_mono hi))
  rw [(wt_integral hv (hf.mono_measure (mixMeasure_mono hev))).2]
  have eq : (fun i => ∫ z, f z ∂mixMeasure E (w i)) =ᶠ[l]
      (fun i => ∫ x, wt f (w i) x ∂joint) := hew.mono fun i hi => (hfw i hi).2
  refine Tendsto.congr' eq.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence _
    (hew.mono fun i hi => (hfw i hi).1.1) ?_ (wt_integral hW hf).1.norm ?_
  · refine hew.mono fun i hi => pos.mono fun x hx => ?_
    simp only [wt, norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le_max (hi _ hx) le_rfl) (norm_nonneg _)
  · exact pos.mono fun x hx => ((ht _ hx).max tendsto_const_nhds).mul tendsto_const_nhds

public theorem measurable_mixRate (b : ℝ) : Measurable (fun s => mixRate (b*s)) :=
  mixRate_mono.measurable.comp (by fun_prop)

omit [BorelSpace E] in
public theorem mixMeasure_zero : mixMeasure E (fun _ => 0) = 0 := by
  simp [mixMeasure_def, mapOrZero_eq_map aemeasurable_zero_measure]

omit [BorelSpace E] in
public theorem nu_zero : nu E 0 = 0 := by
  cases subsingleton_or_nontrivial E
  · rw [nu_of_subsingleton]
  simp [nu_eq, mixRate_zero, mixMeasure_zero]

private theorem mixRate_tendsto_zero : Tendsto mixRate (𝓝 0) (𝓝 0) := by
  have left : Tendsto mixRate (𝓝[<] 0) (𝓝 0) := by
    have he : Tendsto (fun s : ℝ => -s) (𝓝[<] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa using (continuous_neg.continuousWithinAt
        (x := (0:ℝ)) (s := Iio 0)).tendsto,
        mem_of_superset self_mem_nhdsWithin (fun _ h => neg_pos.mpr (mem_Iio.mp h))⟩
    simpa only [Function.comp_def, mixRate_neg, neg_zero, neg_neg]
      using (mixRate_tendsto_right.comp he).neg
  have : ContinuousAt mixRate 0 := by
    rw [continuousAt_iff_continuous_left'_right']
    simp only [ContinuousWithinAt, mixRate_zero]
    exact ⟨left, mixRate_tendsto_right⟩
  simpa only [ContinuousAt, mixRate_zero]

public theorem tendsto_nu_zero {b} (hb : 0 < b) {f : E → ℝ} (hf : Integrable f (nu E b)) :
    Tendsto (fun b => ∫ z, f z ∂nu E b) (𝓝 0) (𝓝 0) := by
  cases subsingleton_or_nontrivial E
  · simp [nu_of_subsingleton]
  simp only [nu_eq] at hf ⊢
  have he : ∫ z, f z ∂mixMeasure E (fun _ => 0) = 0 := by simp [mixMeasure_zero]
  conv_rhs => rw [← he]
  refine tendsto_mixMeasure measurable_mixRate measurable_const (measurable_mixRate b) ?_
    (fun s hs => mixRate_nonneg (mul_nonneg hb.le hs.le)) (fun s _ => ?_) hf
  · filter_upwards [ge_mem_nhds hb] with c hc s hs
    exact mixRate_mono (mul_le_mul_of_nonneg_right hc hs.le)
  · exact mixRate_tendsto_zero.comp (by simpa using
      (tendsto_id (x := 𝓝 (0:ℝ))).mul_const s)

public theorem lintegral_subst_scale {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ s in Ioi 0, f s = ENNReal.ofReal c * ∫⁻ s in Ioi 0, f (c * s) := by
  have h : (c * ·) ⁻¹' Ioi 0 = Ioi 0 := by ext; simp [hc]
  conv_lhs => rw [← Real.smul_map_volume_mul_left hc.ne']
  rw [Measure.restrict_smul, Measure.restrict_map (by fun_prop) measurableSet_Ioi,
    h, lintegral_smul_measure, lintegral_map hf (by fun_prop), abs_of_pos hc]
  rfl

public theorem nu_dilate (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Measure.map (c • ·) (nu E b) = ENNReal.ofReal c • nu E (b*c) := by
  cases subsingleton_or_nontrivial E
  · simp [nu_of_subsingleton]
  rw [nu_eq, nu_eq]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm := mixRate_mono.measurable
  rw [lintegral_map hf (by fun_prop), lintegral_mixMeasure (measurable_mixRate _) (by fun_prop),
    lintegral_smul_measure, lintegral_mixMeasure (measurable_mixRate _) hf,
    lintegral_subst_scale hc (by fun_prop)]
  have h (s) : c * (c * s)⁻¹ = s⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  simp only [mul_assoc, smul_smul, h, smul_eq_mul]

public theorem truncMeasure_add [Nontrivial E] {b : ℝ} (hb : 0 < b) {q : ℕ} (hq : 1 ≤ q) :
    truncMeasure E b q + nu E (b / q) = nu E b := by
  unfold truncMeasure
  rw [nu_eq, nu_eq]
  have hm := mixRate_mono.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_add_measure, lintegral_mixMeasure (by fun_prop) hf,
    lintegral_mixMeasure (measurable_mixRate _) hf,
    lintegral_mixMeasure (measurable_mixRate _) hf,
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hn := mul_nonneg hb.le (mem_Ioi.mp hs).le
  have h : b * s / q ≤ b * s := div_le_self hn (by exact_mod_cast hq)
  rw [div_mul_eq_mul_div, ← add_mul, ← ENNReal.ofReal_add
    (sub_nonneg.mpr (mixRate_mono h)) (mixRate_nonneg (by positivity)), sub_add_cancel]

end OAI.NumberTheory.Langlands.Bose
