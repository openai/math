module

public import OAI.Analysis.Langlands.ConvBasic
public import OAI.Analysis.Langlands.Translate

/-! Continuity of convolutions. -/

@[expose] public section

namespace OAI.Analysis.Langlands
open MeasureTheory MeasureTheory.Measure TopologicalSpace Function Filter Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]

theorem IsSignal.continuous_mulConv {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {μ : Measure G} [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [InnerRegularCompactLTTop μ]
    {f g : G → 𝕜} (hf : IsSignal f) (hg : IsSignal g) :
    Continuous (Langlands.mulConv μ f g) := by
  obtain ⟨C, hC⟩ := hg.bdd
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h := tendsto_integral_norm_sub_mul_left (hf.integrable (μ := μ)) 1
  simp only [one_mul] at h
  have ht : Tendsto (fun y ↦ y * x⁻¹) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_id'.tendsto x).mul_const x⁻¹
  have hz := (h.comp ht).mul_const C
  rw [zero_mul] at hz
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ ?_) hz
  have eq := mulConv_mul_left (μ := μ) f g (y * x⁻¹) x
  rw [inv_mul_cancel_right] at eq
  have hy : IsSignal (fun z ↦ f (y * x⁻¹ * z)) := hf.comp_homeomorph (.mulLeft _)
  rw [eq, dist_eq_norm, ← Pi.sub_apply, ← sub_mulConv hy hf hg]
  exact norm_mulConv_le_right (hy.sub hf).integrable hC x

section

omit [MeasurableSpace G] [BorelSpace G]

variable {E : Type*} [PseudoMetricSpace E] [Zero E] {f : G → E} {ε : ℝ}

theorem eventually_dist_mul_right (hf : Continuous f) (hc : HasCompactSupport f)
    (hε : 0 < ε) : ∀ᶠ z in 𝓝 (1 : G), ∀ x, dist (f (x * z)) (f x) < ε := by
  let := IsTopologicalGroup.leftUniformSpace G
  have h := hc.uniformContinuous_of_continuous hf (Metric.dist_mem_uniformity hε)
  rw [uniformity_eq_comap_nhds_one_left] at h
  obtain ⟨s, hs, hs'⟩ := h
  filter_upwards [hs] with z hz x
  rw [dist_comm]
  exact @hs' (x, x * z) (show x⁻¹ * (x * z) ∈ s by rwa [inv_mul_cancel_left])

theorem eventually_dist_mul_left (hf : Continuous f) (hc : HasCompactSupport f)
    (hε : 0 < ε) : ∀ᶠ z in 𝓝 (1 : G), ∀ x, dist (f (z * x)) (f x) < ε := by
  let := IsTopologicalGroup.rightUniformSpace G
  have h := hc.uniformContinuous_of_continuous hf (Metric.dist_mem_uniformity hε)
  rw [uniformity_eq_comap_nhds_one'] at h
  obtain ⟨s, hs, hs'⟩ := h
  filter_upwards [hs] with z hz x
  rw [dist_comm]
  exact @hs' (x, z * x) (show z * x * x⁻¹ ∈ s by rwa [mul_inv_cancel_right])

end

theorem continuous_measConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure G} [IsFiniteMeasure ν] {f : G → E}
    (hf : Continuous f) (hc : HasCompactSupport f) : Continuous (measConv ν f) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * ν.real univ < ε := by
    have : Tendsto (fun δ ↦ δ * ν.real univ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.mul_const
        (ν.real univ)
    exact (eventually_mem_nhdsWithin.and (this.eventually (gt_mem_nhds hε))).exists
  have ht : Tendsto (fun y ↦ x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_id'.tendsto x).const_mul x⁻¹
  have hi := IsSignal.of_continuous hf hc
  filter_upwards [ht.eventually (eventually_dist_mul_right hf hc hδ)] with y hy
  rw [dist_eq_norm, measConv_apply, measConv_apply, ← integral_sub
    (hi.integrable_measConv _) (hi.integrable_measConv _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (.of_forall fun z ↦ ?_)) hδε
  rw [← dist_eq_norm]
  simpa only [mul_assoc, mul_inv_cancel_left] using (hy (z⁻¹ * x)).le

end OAI.Analysis.Langlands
