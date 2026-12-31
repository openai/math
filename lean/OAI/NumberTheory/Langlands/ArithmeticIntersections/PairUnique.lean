module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraPair
public import OAI.NumberTheory.Langlands.MeasureExt
public import OAI.NumberTheory.Langlands.PolyDensity
import OAI.NumberTheory.Langlands.UnitDecay

/-!
# Uniqueness of spectral measures

We can render locally finite tempered signed measures simply by a pair of temperate
positive measures (with no mutual singularity constraint needed); equality of signed
measures is equality of the sums after rearranging. Total variation is majorized by
the unsigned sum. A `RepresentsKernel` with growth estimates gives the signed measure
`(μ + (-r)⁺ dt, r⁺ dt)`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands Langlands

open _root_.MeasureTheory Langlands.MeasureTheory
open Set Filter SchwartzMap
open scoped ContDiff Real

/-- `μ - ν` extends the prime distribution as a temperate signed measure. -/
structure IsSignedSpectrum (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ)
    (μ ν : Measure ℝ) : Prop where
  pos : μ.HasTemperateGrowth
  neg : ν.HasTemperateGrowth
  represents (f : ℝ → ℂ) : ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ t, angFT f t ∂μ) - (∫ t, angFT f t ∂ν) =
      2 * (π : ℝ) * timeKernel S a b f

variable {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ}
variable {μ ν μ' ν' : Measure ℝ} {r s : ℝ → ℝ}

/-- Uniqueness of the signed measure. -/
lemma IsSignedSpectrum.unique (h : IsSignedSpectrum S a b μ ν)
    (h' : IsSignedSpectrum S a b μ' ν') : μ + ν' = μ' + ν := by
  have := h.pos
  have := h.neg
  have := h'.pos
  have := h'.neg
  refine Measure.ext_of_integral_angFT fun f fd fk => ?_
  have hi (m : Measure ℝ) [m.HasTemperateGrowth] : Integrable (angFT f) m :=
    integrable_angFT_of_hasCompactSupport fd fk
  rw [integral_add_measure (hi μ) (hi ν'), integral_add_measure (hi μ') (hi ν)]
  linear_combination h.represents f fd fk - h'.represents f fd fk

/-- In particular the time kernel extends as a tempered distribution, the inverse
transform of the signed measure (in our sign convention). -/
lemma IsSignedSpectrum.tempered (h : IsSignedSpectrum S a b μ ν) :
    ∃ k : 𝓢(ℝ, ℂ) →L[ℂ] ℂ,
      (∀ f : 𝓢(ℝ, ℂ), HasCompactSupport (⇑f) → k f = timeKernel S a b f) ∧
      ∀ f, 2 * (π : ℝ) * k f = (∫ t, angFT f t ∂μ) - ∫ t, angFT f t ∂ν := by
  have := h.pos
  have := h.neg
  let k : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := (2 * (π : ℝ) : ℂ)⁻¹ •
    (integralCLM ℂ μ - integralCLM ℂ ν : 𝓢(ℝ, ℂ) →L[ℂ] ℂ).comp angFTCLM
  have nz : (2 * (π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by positivity : 0 < 2 * π)
  have hk (f : 𝓢(ℝ, ℂ)) :
      2 * (π : ℝ) * k f = (∫ t, angFT f t ∂μ) - ∫ t, angFT f t ∂ν :=
    mul_inv_cancel_left₀ nz ((∫ t, angFT f t ∂μ) - ∫ t, angFT f t ∂ν)
  exact ⟨k, fun f fk => mul_left_cancel₀ nz ((hk f).trans (h.represents f (f.smooth _) fk)), hk⟩

section

variable [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]

lemma RepresentsKernel.signed (h : RepresentsKernel S a b μ r)
    (hr : IsPolyDensity r) : IsSignedSpectrum S a b
      (μ + weightMeasure volume (fun t => -r t)) (weightMeasure volume r) := by
  have := hr.neg.temperate volume
  refine ⟨inferInstance, hr.temperate volume, fun f fd fk => ?_⟩
  rw [integral_add_measure (integrable_angFT_of_hasCompactSupport fd fk)
    (integrable_angFT_of_hasCompactSupport fd fk), ← h f fd fk]
  have i : ∫ t, angFT f t * r t = (∫ t, angFT f t ∂(weightMeasure volume r)) -
      ∫ t, angFT f t ∂(weightMeasure volume (fun t => -r t)) := by
    simp_rw [mul_comm (angFT f _), ← Complex.real_smul]
    exact hr.integral (angFTCLM (fk.toSchwartzMap fd))
  rw [i]
  abel

lemma integral_eq_density_diff_iff (hr : IsPolyDensity r) (hs : IsPolyDensity s)
    (φ : 𝓢(ℝ, ℂ)) :
    ((∫ t, φ t ∂μ) - (∫ t, φ t * r t) = (∫ t, φ t ∂ν) - ∫ t, φ t * s t) ↔
    ((∫ t, φ t ∂(μ + weightMeasure volume (fun x => s x - r x))) =
      ∫ t, φ t ∂(ν + weightMeasure volume (fun x => r x - s x))) := by
  have := (hr.sub hs).temperate volume
  have := (hs.sub hr).temperate volume
  rw [integral_add_measure φ.integrable φ.integrable, integral_add_measure φ.integrable φ.integrable]
  simp_rw [mul_comm (φ _), ← Complex.real_smul]
  have e := (hs.sub hr).integral (μ := volume) φ
  simp only [neg_sub, sub_smul, integral_sub (hs.integrable φ) (hr.integrable φ)] at e
  constructor
  · intro h
    linear_combination h - e
  · intro h
    linear_combination h + e

lemma RepresentsKernel.measure_eq (h : RepresentsKernel S a b μ r)
    (h' : RepresentsKernel S a b ν s) (hr : IsPolyDensity r) (hs : IsPolyDensity s) :
    μ + weightMeasure volume (fun t => s t - r t) =
      ν + weightMeasure volume (fun t => r t - s t) := by
  have := (hr.sub hs).temperate volume
  have := (hs.sub hr).temperate volume
  refine Measure.ext_of_integral_angFT fun f fd fk => ?_
  exact (integral_eq_density_diff_iff hr hs (angFTCLM (fk.toSchwartzMap fd))).mp
    ((h f fd fk).trans (h' f fd fk).symm)

lemma RepresentsKernel.null_eq (h : RepresentsKernel S a b μ r)
    (h' : RepresentsKernel S a b ν s) (hr : IsPolyDensity r) (hs : IsPolyDensity s)
    {K : Set ℝ} (hK : volume K = 0) : μ K = ν K := by
  simpa only [Measure.add_apply, weightMeasure_absolutelyContinuous _ _ hK, add_zero]
    using congrArg (fun m : Measure ℝ => m K) (h.measure_eq h' hr hs)

lemma RepresentsKernel.singleton_eq (h : RepresentsKernel S a b μ r)
    (h' : RepresentsKernel S a b ν s) (hr : IsPolyDensity r) (hs : IsPolyDensity s)
    (t : ℝ) : μ {t} = ν {t} :=
  h.null_eq h' hr hs (measure_singleton t)

end

lemma RepresentsKernel.ae_eq [μ.HasTemperateGrowth]
    (h : RepresentsKernel S a b μ r) (h' : RepresentsKernel S a b μ s)
    (hr : IsPolyDensity r) (hs : IsPolyDensity s) : r =ᵐ[volume] s := by
  have := μ.isLocallyFiniteMeasure_of_hasTemperateGrowth
  have e := (Measure.add_right_inj μ _ _).mp (h.measure_eq h' hr hs)
  have ae := (withDensity_eq_iff_of_sigmaFinite
    (hs.sub hr).measurable.ennreal_ofReal.aemeasurable
    (hr.sub hs).measurable.ennreal_ofReal.aemeasurable).mp e
  filter_upwards [ae] with t ht
  have := congrArg ENNReal.toReal ht
  simp only [ENNReal.toReal_ofReal'] at this
  grind

namespace IsSpectralPair

lemma temperate (h : IsSpectralPair S a b μ r) : μ.HasTemperateGrowth :=
  h.growth.hasTemperateGrowth_log

lemma poly (h : IsSpectralPair S a b μ r) : IsPolyDensity r :=
  .of_log h.smooth.continuous.measurable h.log_bound

lemma signed (h : IsSpectralPair S a b μ r) : IsSignedSpectrum S a b
    (μ + weightMeasure volume (fun t => -r t)) (weightMeasure volume r) :=
  have := h.temperate
  h.represents.signed h.poly

lemma countable (h : IsSpectralPair S a b μ r) : μ.support.Countable := by
  have := countable_iUnion fun n =>
    (h.discrete _ (isCompact_compactCovering ℝ n)).countable
  simpa [← iUnion_inter, iUnion_compactCovering] using this

lemma le_measure (h : IsSpectralPair S a b μ r)
    [ν.HasTemperateGrowth] (h' : RepresentsKernel S a b ν s)
    (hs : IsPolyDensity s) : μ ≤ ν := by
  have := h.temperate
  apply Measure.le_iff.mpr
  intro U _
  have e : μ μ.supportᶜ = 0 := Measure.support_mem_ae
  rw [← measure_inter_conull e,
    h.represents.null_eq h' h.poly hs
      ((h.countable.mono (inter_subset_right (s := U))).measure_zero _)]
  exact measure_mono inter_subset_left

lemma unique (h : IsSpectralPair S a b μ r) (h' : IsSpectralPair S a b ν s) :
    μ = ν ∧ r = s := by
  have := h.temperate
  have := h'.temperate
  obtain rfl : μ = ν :=
    le_antisymm (h.le_measure h'.represents h'.poly) (h'.le_measure h.represents h.poly)
  exact ⟨rfl, (h.smooth.continuous.ae_eq_iff_eq volume h'.smooth.continuous).mp
    (h.represents.ae_eq h'.represents h.poly h'.poly)⟩

lemma canonical (h : IsSpectralPair S a b μ r) :
    IsSpectralPair S a b (spectralMeasure S a b) (spectralResidual S a b) :=
  Classical.epsilon_spec (p := fun v : Measure ℝ × (ℝ → ℝ) =>
    IsSpectralPair S a b v.1 v.2) ⟨(μ, r), h⟩

lemma eq_spectralMeasure (h : IsSpectralPair S a b μ r) :
    μ = spectralMeasure S a b :=
  (h.unique h.canonical).1

lemma eq_spectralResidual (h : IsSpectralPair S a b μ r) :
    r = spectralResidual S a b :=
  (h.unique h.canonical).2

end IsSpectralPair

/-- Unit-mass bound on variation of the signed representation in `IsSpectralPair.signed`. -/
lemma IsSpectralPair.variation_bound (h : IsSpectralPair S a b μ r) :
    HasUnitBound ((μ + weightMeasure volume (fun t => -r t)) + weightMeasure volume r)
      (fun t => Real.log (2 + |t|)) := by
  obtain ⟨C, hC⟩ := h.log_bound
  exact (h.growth.add (hasUnitBound_weight_log C (fun x => (neg_le_abs _).trans (hC x)))).add
    (hasUnitBound_weight_log C fun x => (le_abs_self _).trans (hC x))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
