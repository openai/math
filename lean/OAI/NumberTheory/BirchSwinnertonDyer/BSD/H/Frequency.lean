module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Mix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t : ℝ}

lemma gwidth_nonneg (s : Finset E) : 0 ≤ gwidth s := by
  exact Frequency.gwidth_nonneg_impl s

lemma gwidth_pair [DecidableEq E] (x y : E) :
    gwidth {x,y} = dist x y := by
  exact Frequency.gwidth_pair_impl x y

lemma gwidth_image [DecidableEq F] (s : Finset E) (f : E →ₗᵢ[ℝ] F) :
    gwidth (s.image f) = gwidth s := by
  exact Frequency.gwidth_image_impl s f

lemma mp_nu [Nontrivial E] (f : E →ₗᵢ[ℝ] F) (t : ℝ) :
    MeasurePreserving (adj f) (nu t) (nu t) := by
  exact Frequency.mp_nu_impl f t

lemma mp_Lam [Nontrivial E] (f : E →ₗᵢ[ℝ] F) :
    MeasurePreserving (adj f) Lam Lam := by
  exact Frequency.mp_Lam_impl f

lemma ae_nu [Nontrivial E] (ht : 0 < t) :
    ae (nu t : Measure E) = ae volume := by
  exact Frequency.ae_nu_impl ht

lemma ae_Lam [Nontrivial E] : ae (Lam : Measure E) = ae volume := by
  exact Frequency.ae_Lam_impl

lemma Lam_real :
    (Lam : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (1/x^2)) := by
  exact Frequency.Lam_real_impl

lemma nu_real (ht : 0 < t) :
    (nu t : Measure ℝ) = volume.withDensity
        (fun x => ENNReal.ofReal (1/(2*t*Real.sinh (x/(2*t)))^2)) := by
  exact Frequency.nu_real_impl ht

lemma nu_real_le (t : ℝ) : (nu t : Measure ℝ) ≤ Lam := by
  exact Frequency.nu_real_le_impl t

/-- Second moment finite, despite infinite mass at zero. -/
lemma integrable_sq_nu (t : ℝ) :
    Integrable (fun x : E => ‖x‖^2) (nu t) := by
  exact Frequency.integrable_sq_nu_impl t

/-- A useful integrability criterion. -/
lemma integrable_nu_of (t : ℝ) {f : E → ℝ}
    (hf : Measurable f) (hz : ∀ᶠ x in 𝓝 0, f x = 0)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C * (1 + ‖x‖)) :
    Integrable f (nu t) := by
  exact Frequency.integrable_nu_of_impl t hf hz hb

lemma Lam_finite {s : Set E} (h : sᶜ ∈ 𝓝 0) : Lam s < ∞ := by
  exact Frequency.Lam_finite_impl h

lemma nu_bound : ∃ C : ℝ≥0, ∀ t, (nu t : Measure E) ≤ C • Lam := by
  exact Frequency.nu_bound_impl

lemma integrable_nu (t : ℝ) {f : E → ℝ} (hf : Integrable f Lam) :
    Integrable f (nu t) := by
  exact Frequency.integrable_nu_impl t hf

lemma tendsto_nu {f : E → ℝ} (hf : Integrable f Lam) :
    Tendsto (fun t => ∫ x, f x ∂nu t) atTop (𝓝 (∫ x, f x ∂Lam)) := by
  exact Frequency.tendsto_nu_impl hf

lemma Lam_dilate {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x : E => c • x) Lam (ENNReal.ofReal c • Lam) := by
  exact Frequency.Lam_dilate_impl hc

lemma nu_dilate {c : ℝ} (hc : 0 < c) (t : ℝ) :
    MeasurePreserving (fun x : E => c • x) (nu t)
      (ENNReal.ofReal c • nu (c*t)) := by
  exact Frequency.nu_dilate_impl hc t

lemma shell_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {e : E} (he : e ≠ 0) {f : E → ℝ} (hf : Continuous f)
    (hhom : ∀ (c : ℝ) x, 0 ≤ c → f (c • x) = c * f x) :
    (∫ q in {q | |⟪e,q⟫| ∈ Set.Ioc a b}, f q ∂Lam) =
      Real.log (b/a) * Real.sqrt (2 * Real.pi) *
        ∫ q, f q ∂stdGaussian E := by
  exact (Frequency.shell_result ha hab he hf hhom).2

lemma shell_integrable {a b : ℝ} (ha : 0 < a) (e : E) :
    IntegrableOn (‖·‖) {q | |⟪e,q⟫| ∈ Set.Icc a b} Lam := by
  exact Frequency.shell_integrable_impl ha e

lemma Lam_density :
    ∃ c : ℝ, 0 < c ∧
      Lam = volume.withDensity (fun x : E =>
        ENNReal.ofReal (c / ‖x‖ ^ (Module.finrank ℝ E + 1))) := by
  exact Frequency.Lam_density_impl

lemma hinge_integrable (a : Pair E) (ha : a.2 < 0) (t : ℝ) :
    Integrable (fun q => max (a.eval q) 0) (nu t) := by
  exact Frequency.hinge_integrable_impl a ha t

lemma hinge_formula (a : Pair E) (ha : a.2 < 0) (ht : 0 < t) :
    (∫ q, max (a.eval q) 0 ∂nu t) =
      -‖a.1‖ * Real.log (1 - Real.exp (a.2/(t * ‖a.1‖))) := by
  exact Frequency.hinge_formula_impl a ha ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
