module

public import OAI.CategoryTheory.Langlands.Fishing.Gauge
public import OAI.NumberTheory.Langlands.CocycleMap

/-!
# Splitting in sigma-compact groups
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set

def CompactDone (S : WireSys C) (X : C) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (e : S.Label (X ⊗ₒ X) G),
    S.IsCocycle X e → S.CanSplit X e

open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable [S.Attained] {e : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X e)

variable [S.Independent] [StandardBorelSpace G]

include h in
theorem root (hs : CompactDone S X) {K : Set G} (hc : IsCompact K)
    (he : ∀ᵐ x ∂e.measure, x ∈ K) : S.CanSplit X e := by
  obtain ⟨a, J, hga, hJ, ha⟩ := reduce h hc he
  have := isCompact_iff_compactSpace.mp hJ
  have : SecondCountableTopology J := inferInstanceAs (SecondCountableTopology (J : Set G))
  have hj : MeasurableEmbedding J.subtype := .subtype_coe hJ.isClosed.measurableSet
  have : StandardBorelSpace J := hJ.isClosed.measurableSet.standardBorel
  obtain ⟨p, hp⟩ := Meter.exists_map hj (m := e.gauge a a)
    (ha.mono fun g hg => ⟨⟨g, hg⟩, rfl⟩)
  have hpc : S.IsCocycle X p := by
    rw [← isCocycle_map_iff J.subtype hj, hp]
    exact h.gauge hga
  apply (canSplit_gauge h.pos hga).mp
  rw [← hp]
  exact (hs J p hpc).map J.subtype hj.measurable

include h in
theorem fill (hs : CompactDone S X) {K : Set G} (hc : IsCompact K)
    (he : ∀ᵐ x ∂e.measure, x ∈ K) :
    ∃ a, S.Splits X e a ∧ ∀ᵐ x ∂a.measure, x ∈ K := by
  obtain ⟨a, ha⟩ := root h hs hc he
  rw [show e = a.edge from ha] at he
  obtain ⟨g, hg⟩ := exists_shift_ae a a hc.isClosed.measurableSet h.pos he
  exact ⟨_, ha.shift g, hg⟩

end OAI.CategoryTheory.Langlands.Fishing
