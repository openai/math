module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Dirichlet energy of real-valued fields; cosine cutoff
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real


open Complex (I)

section
variable {f : ℂ → ℝ} {z : ℂ}

lemma dirDensity_scalar {L : ℂ →L[ℝ] ℝ} (h : HasFDerivAt f L z) :
    dirDensity f z = (L 1^2 + L I^2)/2 := by
  simp [h.hasSpeed.trace,h.speed_eq]

lemma dirDensity_cos {θ : ℂ → ℝ} (hf : DifferentiableAt ℝ f z) (hθ : DifferentiableAt ℝ θ z) :
    dirDensity (fun x ↦ Real.cos (θ x) * f x) z + dirDensity (fun x ↦ Real.sin (θ x) * f x) z =
    dirDensity f z + (f z)^2 * dirDensity θ z := by
  rw [dirDensity_scalar (hθ.hasFDerivAt.cos.fun_mul hf.hasFDerivAt),
    dirDensity_scalar (hθ.hasFDerivAt.sin.fun_mul hf.hasFDerivAt),
    dirDensity_scalar hf.hasFDerivAt,dirDensity_scalar hθ.hasFDerivAt]
  simp

  linear_combination
    (((fderiv ℝ f z) 1 ^ 2 + (fderiv ℝ f z) I ^ 2) / 2 +
      f z ^ 2 * (((fderiv ℝ θ z) 1 ^ 2 + (fderiv ℝ θ z) I ^ 2) / 2)) *
      Real.sin_sq_add_cos_sq (θ z)

end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

lemma ae_diff (f : E → F) : ∀ᵐ x ∂μ, LipAt f x → DifferentiableAt ℝ f x := by
  let t : Set E := {x | LipAt f x}
  choose L s hs hf using (fun x : t ↦ show LipAt f x from x.property)
  obtain ⟨I,hI,he⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x ↦ interior (s x))
    (fun _ ↦ isOpen_interior)
  filter_upwards [(ae_ball_iff hI).mpr (fun x _ ↦ (hf x).ae_differentiableWithinAt_of_mem)]
    with x H hx
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (he.symm.subset
    (mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hs ⟨x,hx⟩)⟩))
  exact (H y hy (interior_subset hy')).differentiableAt (mem_interior_iff_mem_nhds.mp hy')

end

variable {X : Type} [TopologicalSpace X] [Surface X] {f θ : X → ℝ} {x : X}

lemma NiceAt.cos (hf : NiceAt f x) : NiceAt (fun x ↦ Real.cos (f x)) x :=
  (show ContDiffAt ℝ 1 Real.cos (f x) by fun_prop).lipAt.comp_nice hf

lemma NiceAt.sin (hf : NiceAt f x) : NiceAt (fun x ↦ Real.sin (f x)) x :=
  (show ContDiffAt ℝ 1 Real.sin (f x) by fun_prop).lipAt.comp_nice hf

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {s : Set X}

lemma dir_weighted_chart {M : Type*} [MetricSpace M] {f : X → M}
    (c : Chart X) {u : Set ℂ} (hu : MeasurableSet u) (hc : u ⊆ c.source)
    (hf : ∀ x ∈ c '' u, NiceAt f x) {w : X → ℝ≥0∞} (hw : ContinuousOn w (c '' u)) :
    (∫⁻ x in c '' u, w x ∂(dir M).mass f) =
      ∫⁻ z in u, ENNReal.ofReal (dirDensity (f ∘ c) z) * w (c z) := by
  have hmp := (dir M).map_restrict (fun _ hz ↦ c.étAt (hc hz)) (c.injOn.mono hc) f hu
  have hl z (hz : z ∈ u) := (niceAt_chart c (hc hz)).mp (hf _ (mem_image_of_mem _ hz))
  rw [← hmp, lintegral_map' _ ((c.continuousOn.mono hc).aemeasurable hu),
    dir_mass_eq, restrict_withDensity hu, Measure.restrict_restrict hu,
    inter_eq_left.mpr (show u ⊆ {x | LipAt (f ∘ c) x} from fun _ ↦ hl _)]

  · exact lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_dirDensity hl).ennreal_ofReal
      ((hw.comp (c.continuousOn.mono hc) (mapsTo_image ..)).aemeasurable hu)
  · rw [hmp]
    exact hw.aemeasurable (c.measurable_image hu hc)

lemma dir_cos (hs : MeasurableSet s) (hf : ∀ x ∈ s, NiceAt f x) (hθ : ∀ x ∈ s, NiceAt θ x) :
    (dir ℝ).mass (fun x ↦ Real.cos (θ x) * f x) s +
      (dir ℝ).mass (fun x ↦ Real.sin (θ x) * f x) s =
    (dir ℝ).mass f s + ∫⁻ x in s, ENNReal.ofReal (f x ^ 2) ∂(dir ℝ).mass θ := by
  let C x := Real.cos (θ x) * f x
  let S x := Real.sin (θ x) * f x
  rw [← withDensity_apply _ hs,← Measure.add_apply,← Measure.add_apply]
  refine measure_eq_chart hs (fun c u hu hc hcs ↦ ?_)
  have hcf z (hz : z ∈ u) := (niceAt_chart c (hc hz)).mp (hf _ (hcs hz))
  have hcθ z (hz : z ∈ u) := (niceAt_chart c (hc hz)).mp (hθ _ (hcs hz))
  have hcC z (hz : z ∈ u) : LipAt (C ∘ c) z :=
    (niceAt_chart c (hc hz)).mp ((hθ _ (hcs hz)).cos.mul (hf _ (hcs hz)))
  have hcS z (hz : z ∈ u) : LipAt (S ∘ c) z :=
    (niceAt_chart c (hc hz)).mp ((hθ _ (hcs hz)).sin.mul (hf _ (hcs hz)))

  have hw : ContinuousOn (fun x ↦ ENNReal.ofReal (f x ^ 2)) (c '' u) := by
    have hw : ContinuousOn f (c '' u) := fun x hx ↦
      (hf _ ((mapsTo_iff_image_subset.mp hcs) hx)).continuousAt.continuousWithinAt
    exact ENNReal.continuous_ofReal.comp_continuousOn (hw.pow 2)
  rw [Measure.add_apply, Measure.add_apply, withDensity_apply _ (c.measurable_image hu hc),
    dir_weighted_chart _ hu hc (fun x hx ↦ hθ x ((mapsTo_iff_image_subset.mp hcs) hx)) hw,
    (dir ℝ).patch c C hu hc,(dir ℝ).patch c S hu hc,(dir ℝ).patch c f hu hc,
    dir_mass hu hcC,dir_mass hu hcS,dir_mass hu hcf,
    ← lintegral_add_left' (aemeasurable_dirDensity hcC).ennreal_ofReal,
    ← lintegral_add_left' (aemeasurable_dirDensity hcf).ennreal_ofReal]
  refine lintegral_congr_ae ((ae_restrict_iff' hu).mpr ?_)
  filter_upwards [ae_diff (f ∘ c), ae_diff (θ ∘ c)] with z hf hθ hz
  rw [← ENNReal.ofReal_add (dirDensity_nonneg ..) (dirDensity_nonneg ..),
    mul_comm,← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (dirDensity_nonneg ..)
      (mul_nonneg (sq_nonneg _) (dirDensity_nonneg ..))]
  exact congrArg _ (dirDensity_cos (hf (hcf z hz)) (hθ (hcθ z hz)))

lemma dir_cos_real (hs : MeasurableSet s) (hK : IsCompact s)
    (hf : ∀ x ∈ s, NiceAt f x) (hθ : ∀ x ∈ s, NiceAt θ x) :
    ((dir ℝ).mass (fun x ↦ Real.cos (θ x) * f x)).real s +
      ((dir ℝ).mass (fun x ↦ Real.sin (θ x) * f x)).real s =
    ((dir ℝ).mass f).real s + ∫ x in s, f x ^ 2 ∂(dir ℝ).mass θ := by
  have hC := dir_mass_lt_top (f:=fun x ↦ Real.cos (θ x) * f x) hK (fun x hx ↦ (hθ x hx).cos.mul (hf x hx))
  have hS := dir_mass_lt_top (f:=fun x ↦ Real.sin (θ x) * f x) hK (fun x hx ↦ (hθ x hx).sin.mul (hf x hx))
  have h := dir_cos hs hf hθ
  have hi : ContinuousOn (fun x ↦ f x ^ 2) s :=
    (show ContinuousOn f s from fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt).pow 2
  obtain ⟨h1,h2⟩ := (ENNReal.add_lt_top.mp (h ▸ ENNReal.add_lt_top.mpr ⟨hC,hS⟩))
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add hC.ne hS.ne, h, ENNReal.toReal_add h1.ne h2.ne,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hi.aemeasurable hs).aestronglyMeasurable]

lemma dir_cos_bound (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, NiceAt f x) (hθ : ∀ x ∈ s, NiceAt θ x)
    {D : ℝ} (hD : ∀ x ∈ s, |f x| ≤ D) :
    (dir ℝ).mass (fun x ↦ Real.cos (θ x) * f x) s +
      (dir ℝ).mass (fun x ↦ Real.sin (θ x) * f x) s ≤
    (dir ℝ).mass f s + ENNReal.ofReal (D^2) * (dir ℝ).mass θ s := by
  rw [dir_cos hs hf hθ,← setLIntegral_const]
  exact add_le_add le_rfl (lintegral_mono_ae ((ae_restrict_mem hs).mono fun x hx ↦
    ENNReal.ofReal_le_ofReal (sq_le_sq' (abs_le.mp (hD x hx)).1 (abs_le.mp (hD x hx)).2)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
