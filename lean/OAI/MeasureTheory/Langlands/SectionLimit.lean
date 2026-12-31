module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Almost sure subsequence convergence for metric fields -/

public section

namespace OAI.MeasureTheory.Langlands

open Filter _root_.MeasureTheory Topology

/-- AE subsequence convergence following integrated convergence
of squared distance; arbitrary target spaces at each sample. -/
theorem ae_subseq_of_dist_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Type*} [∀ i, PseudoMetricSpace (X i)]
    {f : ℕ → ∀ i, X i} {g : ∀ i, X i}
    (hi : ∀ n, Integrable (fun i => dist (f n i) (g i) ^ 2) μ)
    (h : Tendsto (fun n => ∫ i, dist (f n i) (g i) ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ i ∂μ, Tendsto (fun n => f (φ n) i) atTop (𝓝 (g i)) := by
  let d n i := dist (f n i) (g i) ^ 2
  have hm : TendstoInMeasure μ d atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    have hl := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hl
    apply hl.congr
    intro n
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr (fun _ => (Real.enorm_of_nonneg (sq_nonneg _)).symm)
  obtain ⟨φ,hφ,hd⟩ := hm.exists_seq_tendsto_ae
  refine ⟨φ,hφ,hd.mono fun i hi => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simpa [d] using hi.sqrt

end OAI.MeasureTheory.Langlands
