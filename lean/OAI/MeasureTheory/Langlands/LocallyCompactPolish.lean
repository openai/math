module

public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Locally compact second countable spaces are Polish
-/

public section

namespace OAI.MeasureTheory.Langlands

open Topology TopologicalSpace Filter UniformSpace

lemma polishSpace_of_lc (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] : PolishSpace X := by
  let := metrizableSpaceMetric X
  let f : X → Completion X := (↑)
  have hf : IsDenseEmbedding f := Completion.isDenseEmbedding_coe
  have ho : IsOpen (Set.range f) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds x
    have hm := hf.closure_image_mem_nhds hn
    rw [(hK.image hf.continuous).isClosed.closure_eq] at hm
    exact mem_of_superset hm (Set.image_subset_range _ _)
  have := ho.polishSpace
  exact hf.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

end OAI.MeasureTheory.Langlands
