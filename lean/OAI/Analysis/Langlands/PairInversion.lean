module

public import OAI.Analysis.Langlands.PairedFourierCoordinates
import Mathlib.Analysis.Fourier.Inversion

/-!
# Inversion for the paired Fourier transform
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace FourierTransform NNReal

namespace OAI.Analysis.Langlands

open MeasureTheory.Langlands

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {μ : Measure E}

variable [MeasurableSpace F] [BorelSpace E] [BorelSpace F] {ν : Measure F}

omit [NormedSpace ℂ V] in
private lemma transfer {e : E ≃L[ℝ] F} {a : ℝ≥0} (ha : 0 < a) (h : μ.map e = a • ν)
    {f : E → V} (hf : Integrable f μ) :
    Integrable (f ∘ e.symm) ν := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  apply (integrable_smul_measure (by positivity : (a : ENNReal) ≠ 0) (by simp)).mp
  change Integrable _ (a • ν)
  rw [← h, he.integrable_map_iff]
  simpa only [Function.comp_def, e.symm_apply_apply]

variable [CompleteSpace V] {c : ℝ} {f : E → V} {x : E}

/-- Fourier inversion at a point of continuity. -/
lemma PairNormalization.inversion (h : PairNormalization B μ ν c)
    (hf : Integrable f μ) (hg : Integrable (pairFT B μ f) ν) (hx : ContinuousAt f x) :
    pairFT B.flip ν (pairFT B μ f) (-x) = c • f x := by
  obtain ⟨n, e, d, a, b, hB, hμ, hν, ha, hb, rfl⟩ := h
  rw [mapOrZero_eq_map e.continuous.measurable.aemeasurable] at hμ
  rw [mapOrZero_eq_map d.continuous.measurable.aemeasurable] at hν
  let k := f ∘ e.symm
  have hi := transfer hb hν hg
  have he : pairFT B μ f ∘ d.symm = (a : ℝ) • 𝓕⁻ k := by
    ext t
    rw [Function.comp_apply, pairFT_eq_fourierInv hB hμ, d.apply_symm_apply]
    rfl
  rw [he] at hi
  have hj : Integrable (𝓕⁻ k) := by
    have ha' : (a : ℝ) ≠ 0 := by positivity
    simpa only [inv_smul_smul₀ ha'] using hi.smul (a : ℝ)⁻¹
  have hf' : Integrable (𝓕 k) := by
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hj.comp_neg
  have hc : ContinuousAt k (e x) := ContinuousAt.comp (by simpa) e.symm.continuous.continuousAt
  have hinv : 𝓕 (𝓕⁻ k) (e x) = f x :=
    ((transfer ha hμ hf).fourier_fourierInv_eq hf' hc).trans (by simp)
  have hsm : 𝓕 ((a : ℝ) • 𝓕⁻ k) (e x) = (a : ℝ) • 𝓕 (𝓕⁻ k) (e x) := by
    simp only [Real.fourier_eq, Pi.smul_apply, Circle.smul_def, smul_comm _ (a : ℝ), integral_smul]
  have hB' : ∀ y x, B.flip y x = ⟪d y, e x⟫ :=
    fun y x ↦ (hB x y).trans (real_inner_comm ..)
  rw [pairFT_eq_fourierInv hB' hν, he, Real.fourierInv_eq_fourier_neg, map_neg, neg_neg,
    hsm, hinv, smul_smul, mul_comm]

lemma PairNormalization.inversion' (h : PairNormalization B μ ν c)
    (hf : Integrable f μ) (hg : Integrable (pairFT B μ f) ν)
    (hc : Continuous f) (x : E) :
    pairFT B.flip ν (pairFT B μ f) x = c • f (-x) := by
  simpa using h.inversion hf hg (hc.continuousAt (x := -x))

/-- Test a normalization with a single function and point. -/
lemma pairNormalization_of_test [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [B.IsPerfPair] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hf : Integrable f μ) (hg : Integrable (pairFT B μ f) ν)
    (hx : ContinuousAt f x) (hne : f x ≠ 0)
    (he : pairFT B.flip ν (pairFT B μ f) (-x) = c • f x) :
    PairNormalization B μ ν c := by
  obtain ⟨d, hd⟩ := exists_pairNormalization B μ ν
  have h : (c - d) • f x = 0 := by rw [sub_smul, ← he, hd.inversion hf hg hx, sub_self]
  obtain rfl := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hne)
  exact hd

end OAI.Analysis.Langlands
