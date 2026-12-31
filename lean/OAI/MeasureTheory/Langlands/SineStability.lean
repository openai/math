module

public import OAI.Analysis.Langlands.Sine
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Weak convergence from sine tests

For the determination step of P4 `windows:measure` we use real exponential
moments instead of distributions. The exponential moments of the kernel are
strictly positive; we can therefore recover all exponential moments of the
unknown compactly supported measure.
-/

public section

namespace OAI.MeasureTheory.Langlands

open Analysis.Langlands

open _root_.MeasureTheory Filter Topology
open scoped Real NNReal

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : Set ℝ}

open ProbabilityTheory

private lemma integrable_exp (hc : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact ContinuousOn.integrableOn_compact hc (by fun_prop)

lemma ext_of_sineTransform (hc : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) (hn : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ p, sineTransform μ p = sineTransform ν p) : μ = ν := by
  have he : mgf id μ = mgf id ν := by
    ext t
    change ∫ x, Real.exp (t * x) ∂μ = ∫ x, Real.exp (t * x) ∂ν
    refine mul_right_cancel₀ (integral_exp_mul_sineHat_pos (-t)).ne' ?_
    rw [← (integral_exp_mul_sineTransform μ (integrable_exp hc hm t)).2,
      ← (integral_exp_mul_sineTransform ν (integrable_exp hc hn t)).2, funext h]
  have hz : μ = 0 ↔ ν = 0 := by
    have h0 := congrFun he 0
    rw [mgf_zero', mgf_zero'] at h0
    rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff, h0, measureReal_eq_zero_iff,
      Measure.measure_univ_eq_zero]
  have hint : integrableExpSet id μ = Set.univ :=
    Set.eq_univ_of_forall fun t => integrable_exp hc hm t
  apply Measure.ext_of_complexMGF_id_eq
  exact funext fun z => eqOn_complexMGF_of_mgf' he hz (by simp [hint])

lemma continuous_sineTransform_left (p : ℝ) :
    Continuous (fun m : FiniteMeasure ℝ => sineTransform m p) :=
  FiniteMeasure.continuous_integral_boundedContinuousFunction
    (.ofNormedAddCommGroup (fun x => sineHat (x - p)) (by fun_prop) 1 fun x => by
      rw [Real.norm_of_nonneg (sineHat_nonneg _)]
      exact sineHat_le_one _)

lemma mass_le_sum_sineTransform (hc : IsCompact K) :
    ∃ S : Finset ℝ, ∀ m : FiniteMeasure ℝ, (∀ᵐ x ∂m.toMeasure, x ∈ K) →
      (m.mass : ℝ) ≤ 2 * ∑ p ∈ S, sineTransform m p := by
  let U := fun p => {x | (1 : ℝ) < 2 * sineHat (x - p)}
  have hcov : K ⊆ ⋃ p, U p := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x - 1 / 2, ?_⟩
    change 1 < 2 * sineHat (x - (x - 1 / 2))
    rw [sub_sub_cancel, sineHat_of_mem ⟨by norm_num, by norm_num⟩,
      mul_one_div, Real.sin_pi_div_two]
    norm_num
  obtain ⟨S, hs⟩ := hc.elim_finite_subcover U
    (fun _ => isOpen_lt continuous_const (by fun_prop)) hcov
  refine ⟨S, fun m hm => ?_⟩
  calc
    (m.mass : ℝ) = ∫ _, (1 : ℝ) ∂m := by rw [integral_const, smul_eq_mul, mul_one]; rfl
    _ ≤ ∫ x, 2 * ∑ p ∈ S, sineHat (x - p) ∂m := by
      apply integral_mono_ae (integrable_const _)
        ((integrable_finsetSum S (fun p _ => integrable_sineHat_sub ..)).const_mul _)
      filter_upwards [hm] with x hx
      obtain ⟨p, hp, hx'⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact (show 1 < 2 * sineHat (x - p) from hx').le.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ => sineHat_nonneg _) hp) (by norm_num))
    _ = 2 * ∑ p ∈ S, sineTransform m p := by
      rw [integral_const_mul, integral_finsetSum S (fun p _ => integrable_sineHat_sub ..)]
      rfl

lemma isCompact_finiteMeasure (hc : IsCompact K) (C : ℝ≥0) :
    IsCompact {m : FiniteMeasure ℝ | m.mass ≤ C ∧ ∀ᵐ x ∂m.toMeasure, x ∈ K} := by
  simp_rw [ae_iff, ← FiniteMeasure.null_iff_toMeasure_null]
  exact isCompact_setOfPred_finiteMeasure_le_of_isCompact C hc

variable {ι : Type*} {l : Filter ι} {ms : ι → FiniteMeasure ℝ}

/-- Existence of a weak limit from pointwise convergence of sine tests on
measures with common compact support. -/
lemma exists_tendsto_of_sineTransform [l.NeBot] (hc : IsCompact K)
    (hm : ∀ᶠ i in l, ∀ᵐ x ∂(ms i).toMeasure, x ∈ K)
    {r : ℝ → ℝ} (hr : ∀ p : ℝ, Tendsto (fun i => sineTransform (ms i) p) l (𝓝 (r p))) :
    ∃ m : FiniteMeasure ℝ, (∀ᵐ x ∂m.toMeasure, x ∈ K) ∧
      Tendsto ms l (𝓝 m) ∧ ∀ p, sineTransform m p = r p := by
  obtain ⟨S, hS⟩ := mass_le_sum_sineTransform hc
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ i in l, 2 * ∑ p ∈ S, sineTransform (ms i) p ≤ C :=
    ((tendsto_finsetSum S (fun p _ => hr p)).const_mul 2).isBoundedUnder_le
  let A := {m : FiniteMeasure ℝ | m.mass ≤ C.toNNReal ∧ ∀ᵐ x ∂m.toMeasure, x ∈ K}
  have hA : ∀ᶠ i in l, ms i ∈ A := by
    filter_upwards [hm, hC] with i him hiC
    exact ⟨NNReal.coe_le_coe.mp
      (((hS _ him).trans hiC).trans (Real.le_coe_toNNReal _)), him⟩
  have hAc : IsCompact A := isCompact_finiteMeasure hc _
  have main (m : FiniteMeasure ℝ) (h : MapClusterPt m l ms) (p : ℝ) :
      sineTransform m p = r p := by
    have h1 := h.continuousAt_comp (continuous_sineTransform_left p).continuousAt
    have h2 : ClusterPt (sineTransform m p) (𝓝 (r p)) := ClusterPt.mono h1 (hr p)
    exact not_ne_iff.mp fun hne => h2.ne (disjoint_nhds_nhds.mpr hne).eq_bot
  obtain ⟨m, hmA, hmcl⟩ := hAc.exists_mapClusterPt_of_frequently hA.frequently
  refine ⟨m, hmA.2, ?_, main m hmcl⟩
  refine hAc.tendsto_nhds_of_unique_mapClusterPt hA fun n hn hncl => ?_
  exact FiniteMeasure.toMeasure_injective (ext_of_sineTransform hc hn.2 hmA.2
    fun p => (main n hncl p).trans (main m hmcl p).symm)

lemma tendsto_of_sineTransform (hc : IsCompact K)
    (hm : ∀ᶠ i in l, ∀ᵐ x ∂(ms i).toMeasure, x ∈ K)
    {m : FiniteMeasure ℝ} (h : ∀ᵐ x ∂m.toMeasure, x ∈ K)
    (hr : ∀ p : ℝ, Tendsto (fun i => sineTransform (ms i) p) l (𝓝 (sineTransform m p))) :
    Tendsto ms l (𝓝 m) := by
  rcases l.eq_or_neBot with rfl | hne
  · exact tendsto_bot
  obtain ⟨n, hn, ht, hr'⟩ := exists_tendsto_of_sineTransform hc hm hr
  exact FiniteMeasure.toMeasure_injective (ext_of_sineTransform hc hn h hr') ▸ ht

end OAI.MeasureTheory.Langlands
