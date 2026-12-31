module

public import OAI.CategoryTheory.Langlands.Fishing.Pair
import OAI.MeasureTheory.Langlands.BorelSections

/-!
# Selecting gauge
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open MeasureTheory.Langlands NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter _root_.MeasureTheory Set

section
variable {G D : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace D] [T2Space D] [SecondCountableTopology D]
  [MeasurableSpace D] [BorelSpace D]

private theorem section_pair {R : Set (G × D × D)} (hc : IsCompact R) (hne : R.Nonempty) :
    ∃ f : D × D → G, Measurable f ∧ ∀ y ∈ Prod.snd '' R, (f y, y) ∈ R := by
  have := hne.to_subtype
  have := isCompact_iff_compactSpace.mp hc
  obtain ⟨s, hs, he⟩ := measurable_section (continuous_subtype_val (p := (· ∈ R))).snd
  refine ⟨_, (measurable_subtype_coe.comp hs).fst, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h : (s x.2).val.2 = x.2 := he ⟨x, hx⟩
  change ((s x.2).val.1, x.2) ∈ R
  rw [show ((s x.2).val.1, x.2) = (s x.2).val from Prod.ext rfl h.symm]
  exact (s x.2).property

theorem dispatch {m : Measure (G × D × D)} {μ : Measure D} [IsProbabilityMeasure μ]
    (hm : m.map Prod.snd = μ.prod μ) (hc : IsCompact m.support) :
    ∃ z, ∃ f : D → G, Measurable f ∧ ∀ᵐ y ∂μ, (f y, z, y) ∈ m.support := by
  have h : ∀ᵐ p ∂(μ.prod μ), p ∈ Prod.snd '' m.support := by
    rw [← hm]
    apply (ae_map_iff measurable_snd.aemeasurable
      (hc.image continuous_snd).isClosed.measurableSet).mpr
    filter_upwards [Measure.support_mem_ae] with p hp using ⟨p, hp, rfl⟩
  obtain ⟨_, p, hp, -⟩ := h.exists
  obtain ⟨f, hf, he⟩ := section_pair hc ⟨p, hp⟩
  obtain ⟨z, hz⟩ := (Measure.ae_ae_of_ae_prod h).exists
  refine ⟨z, fun y => f (z,y), by fun_prop, ?_⟩
  filter_upwards [hz] with y hy using he _ hy

end

open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable [S.Attained] {e : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X e) (B : Bays G)

variable [S.Independent] [StandardBorelSpace G]

theorem choose_light {K : Set G} (hc : IsCompact K) (he : ∀ᵐ x ∂e.measure, x ∈ K) :
    ∃ z, ∃ f : Signals → G, Measurable f ∧
      (∀ᵐ y ∂(lights h B).law, (f y, z, y) ∈ (pool h B).law.support) ∧
      (B.halo z).Nonempty ∧ IsCompact (B.halo z) := by
  have st := pool_stream h B
  have hp : IsCompact (pool h B).law.support := by
    refine (hc.prod isCompact_univ).of_isClosed_subset Measure.isClosed_support fun p hw => ?_
    exact ⟨st.small hc.isClosed he hw (st.halo hw), trivial⟩
  have := (lights h B).law_prob h.pos
  obtain ⟨z, f, hf, hs⟩ := dispatch (pool_marginal h B) hp
  obtain ⟨y, hy⟩ := hs.exists
  exact ⟨z, f, hf, hs, ⟨f y, st.halo hy⟩, hc.of_isClosed_subset (B.closed _)
    (st.small hc.isClosed he hy)⟩

end OAI.CategoryTheory.Langlands.Fishing
