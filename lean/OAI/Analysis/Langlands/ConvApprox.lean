module

public import OAI.Analysis.Langlands.Conv
public import OAI.Analysis.Langlands.ConvCont
public import OAI.Analysis.Langlands.SignalDensity

/-!
# Approximate identities

L¹ approximation (and uniform approximation if continuous) by convolution with
a probability measure concentrated near `1`. We state epsilon-delta versions.
-/

@[expose] public section

namespace OAI.Analysis.Langlands
open MeasureTheory MeasureTheory.Measure TopologicalSpace Function Filter Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {f : G → E} {ε : ℝ}

theorem norm_measConv_sub_le (hf : IsSignal f) {ν : Measure G} [IsProbabilityMeasure ν]
    (x : G) (c : E) :
    ‖measConv ν f x - c‖ ≤ ∫ y, ‖f (y⁻¹ * x) - c‖ ∂ν := by
  have eq : ∫ y, f (y⁻¹ * x) - c ∂ν = measConv ν f x - c := by
    rw [integral_sub (hf.integrable_measConv _) (integrable_const _)]
    simp [measConv]
  rw [← eq]
  exact norm_integral_le_integral_norm _

theorem exists_nhds_one_measConv_dist_le (hc : Continuous f) (h : HasCompactSupport f)
    (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ (ν : Measure G), IsProbabilityMeasure ν → ν Uᶜ = 0 →
      ∀ x, dist (measConv ν f x) (f x) ≤ ε := by
  have ht : Tendsto (fun y : G ↦ y⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : G))
  refine ⟨_, ht.eventually (eventually_dist_mul_left hc h hε), fun ν hν hu x ↦ ?_⟩
  change ∀ᵐ y ∂ν, ∀ x, dist (f (y⁻¹ * x)) (f x) < ε at hu
  rw [dist_eq_norm]
  calc
    _ ≤ _ := norm_measConv_sub_le (.of_continuous hc h) x (f x)
    _ ≤ ∫ _ : G, ε ∂ν :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
        (hu.mono fun y hy ↦ by simpa only [dist_eq_norm] using (hy x).le)
    _ = ε := by simp

variable [MeasurableMul₂ G] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]

theorem integral_norm_measConv_sub_le [IsFiniteMeasureOnCompacts μ]
    {g : G → E} (hf : IsSignal f) (hg : IsSignal g) {ν : Measure G} [IsProbabilityMeasure ν] :
    ∫ x, ‖measConv ν f x - g x‖ ∂μ ≤ ∫ y, ∫ x, ‖f (y⁻¹ * x) - g x‖ ∂μ ∂ν := by
  have hi : Integrable (uncurry fun x y ↦ ‖f (y⁻¹ * x) - g x‖) (μ.prod ν) :=
    (hf.integrable_measConv_prod.sub (hg.integrable.comp_fst ν)).norm
  rw [← integral_integral_swap hi]
  exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi.integral_prod_left
    (.of_forall fun x ↦ norm_measConv_sub_le hf x (g x))

variable [IsLocallyFiniteMeasure μ] [InnerRegularCompactLTTop μ]

theorem exists_nhds_one_integral_norm_measConv_sub_le (hf : IsSignal f) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ (ν : Measure G), IsProbabilityMeasure ν → ν Uᶜ = 0 →
      ∫ x, ‖measConv ν f x - f x‖ ∂μ ≤ ε := by
  have h := tendsto_integral_norm_sub_mul_left (hf.integrable (μ := μ)) 1
  simp only [one_mul] at h
  have ht : Tendsto (fun y : G ↦ y⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : G))
  refine ⟨_, h.comp ht (ge_mem_nhds hε), fun ν hν hu ↦ ?_⟩
  calc
    _ ≤ _ := integral_norm_measConv_sub_le hf hf
    _ ≤ ∫ _ : G, ε ∂ν := integral_mono_of_nonneg
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (integrable_const _) hu
    _ = ε := by simp

theorem exists_nhds_one_integral_norm_mulConv_sub_le_left {f : G → ℝ}
    (hf : IsSignal f) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ (g : G → ℝ), IsSignal g → 0 ≤ g → (∫ x, g x ∂μ) = 1 →
      support g ⊆ U → ∫ x, ‖mulConv μ g f x - f x‖ ∂μ ≤ ε := by
  obtain ⟨U, hU, h⟩ := exists_nhds_one_integral_norm_measConv_sub_le (μ := μ) hf hε
  refine ⟨U, hU, fun g hg h0 h1 hs ↦ ?_⟩
  rw [← measConv_densityMeasure hg.measurable h0]
  exact h _ ⟨by rw [densityMeasure_univ hg.integrable h0, h1, ENNReal.ofReal_one]⟩
    ((ae_densityMeasure_mem_support μ hg.measurable).mono fun _ ↦ fun hx ↦ hs hx)

theorem exists_nhds_one_integral_norm_mulConv_sub_le_right [IsInvInvariant μ] {f : G → ℝ}
    (hf : IsSignal f) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ (g : G → ℝ), IsSignal g → 0 ≤ g → (∫ x, g x ∂μ) = 1 →
      support g ⊆ U → ∫ x, ‖mulConv μ f g x - f x‖ ∂μ ≤ ε := by
  have hi : IsSignal (fun x ↦ f x⁻¹) := hf.comp_homeomorph (.inv _)
  obtain ⟨U, hU, h⟩ := exists_nhds_one_integral_norm_mulConv_sub_le_left (μ := μ) hi hε
  have ht : Tendsto (fun y : G ↦ y⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : G))
  refine ⟨_, ht hU, fun g hg h0 h1 hs ↦ ?_⟩
  rw [← integral_inv_eq_self]
  simp_rw [mulConv_inv]
  refine h _ (hg.comp_homeomorph (.inv _)) (fun x ↦ h0 x⁻¹)
    ((integral_inv_eq_self ..).trans h1) fun x hx ↦ ?_
  have : x⁻¹⁻¹ ∈ U := hs (a := x⁻¹) hx
  simpa using this

end OAI.Analysis.Langlands
