module

public import OAI.MeasureTheory.Langlands.CompactSubgroupHaar

/-!
# Comparing nearby subgroup probabilities
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory Topology Set
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G] {S : Subgroup G}

/-- For a measure right invariant under compact S, evaluation as an average
of evaluations on S-cosets. -/
theorem measure_eq_subHaar_average (hS : IsCompact (S : Set G))
    (μ : Measure G) [SFinite μ]
    (hμ : ∀ x ∈ S, μ.map (· * x) = μ) {A : Set G} (hA : MeasurableSet A) :
    μ A = ∫⁻ x, subHaar S ((x * ·) ⁻¹' A) ∂μ := by
  have := prob_subHaar hS
  let B := (fun p : G × G => p.1 * p.2) ⁻¹' A
  have hB : MeasurableSet B := measurable_mul hA
  change _ = ∫⁻ x, subHaar S (Prod.mk x ⁻¹' B) ∂μ
  rw [← Measure.prod_apply hB, Measure.prod_apply_symm hB]
  calc
    _ = ∫⁻ _x, μ A ∂subHaar S := by simp
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_subHaar S] with x hx
      change μ A = μ ((· * x) ⁻¹' A)
      rw [← Measure.map_apply (measurable_mul_const _) hA, hμ _ hx]


/-- If also concentrated near S, two-sided comparison with small thickening
(of the target set only). -/
theorem subHaar_compare (hS : IsCompact (S : Set G))
    (μ : Measure G) [SFinite μ]
    (hμ : ∀ x ∈ S, μ.map (· * x) = μ)
    {V : Set G} (hc : ∀ᵐ x ∂μ, x ∈ V * (S : Set G))
    (hv : ∀ x ∈ V, x⁻¹ ∈ V)
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : V * A ⊆ B) :
    μ A ≤ μ univ * subHaar S B ∧ μ univ * subHaar S A ≤ μ B := by
  have h (x : G) (hx : x ∈ V * (S : Set G)) :
      subHaar S ((x * ·) ⁻¹' A) ≤ subHaar S B ∧
      subHaar S A ≤ subHaar S ((x * ·) ⁻¹' B) := by
    obtain ⟨v,hv',s,hs,rfl⟩ := hx
    have he (C : Set G) (hC : MeasurableSet C) :
        subHaar S ((v * s * ·) ⁻¹' C) = subHaar S ((v * ·) ⁻¹' C) := by
      simp only [mul_assoc]
      exact (Measure.map_apply (measurable_const_mul _) (measurable_const_mul _ hC)).symm.trans
        (by rw [map_mul_subHaar hs])
    rw [he A hA, he B hB]
    constructor
    · exact measure_mono (fun y hy => hab ⟨_, hv _ hv', _, hy, inv_mul_cancel_left v y⟩)
    · exact measure_mono (fun _ hy => hab ⟨_, hv', _, hy, rfl⟩)

  constructor
  · rw [measure_eq_subHaar_average hS μ hμ hA, mul_comm, ← lintegral_const]
    exact lintegral_mono_ae (hc.mono fun x hx => (h x hx).1)
  · rw [measure_eq_subHaar_average hS μ hμ hB, mul_comm, ← lintegral_const]
    exact lintegral_mono_ae (hc.mono fun x hx => (h x hx).2)

/-- Uniqueness up to scale. -/
theorem eq_smul_subHaar (hS : IsCompact (S : Set G))
    (μ : Measure G) [SFinite μ]
    (hμ : ∀ x ∈ S, μ.map (· * x) = μ)
    (hc : ∀ᵐ x ∂μ, x ∈ S) :
    μ = μ univ • subHaar S := by
  ext A hA
  exact le_antisymm_iff.mpr (subHaar_compare hS μ hμ (V := 1)
    (by simpa) (by simp) hA hA (by simp))

end OAI.MeasureTheory.Langlands
