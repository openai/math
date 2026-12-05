module

public import OAI.GeometricTopology.TorusSubdivision.PlugRestriction

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section
namespace SubdivisionCell

lemma prev_mono (g : SubdivisionCell) {A B : Set CompactifiedSpace} (h : A ⊆ B) :
    g.previousHeights A ⊆ g.previousHeights B :=
  image_mono (inter_subset_inter Subset.rfl (preimage_mono h))

lemma prev_empty (g : SubdivisionCell) {F : Set CompactifiedSpace}
    (p : Disjoint g.wholeBand F) : g.previousHeights F =∅ := by
  apply eq_empty_iff_forall_notMem.mpr; rintro x ⟨y, ⟨t, h⟩, rfl⟩
  exact disjoint_left.mp p (remainder_subset (g := g) (mem_image_of_mem g.chart.map t)) h

end SubdivisionCell

namespace PluggedBand
variable {f : AttachingRegion → Prop} {g : SubdivisionCell} {F S V : Set CompactifiedSpace} {b : CompactGraph S V} (r : g.Compatible b F)
    {I : HeightInterval} {i : I.closedInterval ⊆ g.subdivision.heightUnion} (h : PluggedBand f g F I i)
include r
lemma finite_previousHeights (k : h.perforatedBand.Index) :
    ((h.child k).previousHeights F).Finite := by
  refine r.finite_heights.subset ?_; rintro s ⟨x, ⟨m, t⟩, rfl⟩
  let f := (h.perforatedBand.tori.charts k).e; refine ⟨(f x.1, x.2), ⟨?_, t⟩, rfl⟩
  exact ⟨interior_subset (h.perforatedBand.tori.inside _ (mem_image_of_mem _ m.1)), i ((h.child k).subdivision.intervals_subset m.2)⟩
omit r

lemma finite_intersection_heights (a k : h.perforatedBand.Index) :
    ((h.child a).previousHeights (h.plugImage k)).Finite := by
  classical
  let p : HeightInterval.Subinterval I := (h.placement a).t
  refine ((((h.placement k).finite_exceptional_heights a).insert p.q.a).insert p.q.z).subset ?_
  rintro l ⟨x, ⟨m, w⟩, rfl⟩
  let z := ((h.perforatedBand.tori.charts a).e x.1, x.2)
  have b : z∈(h.placement k).plugImage := g.chart.isOpenEmbedding_map.injective.mem_set_image.mp w -- defeq
  by_cases v : z ∈ (h.placement k).half
  · obtain u : a = k := Classical.byContradiction (fun f => disjoint_left.mp (h.perforatedBand.tori.disjoint f)
      (show z.1 ∈ (h.perforatedBand.tori.charts a).solidImage from mem_image_of_mem _ m.1) v.1)
    subst k; have k : x.2 ∈ p.q.closedInterval := v.2; have v : x.2 ∈ p.leftInterval.closedInterval ∪ p.rightInterval.closedInterval := subset_of_eq (IntervalSubdivision.when_some p) m.2
    rcases v with d|d
    · exact Or.inr (Or.inl (le_antisymm d.2 k.1))
    exact Or.inl (le_antisymm k.2 d.1)
  exact Or.inr (Or.inr ⟨z, ⟨⟨mem_image_of_mem _ m.1, mem_univ _⟩, b, v⟩, rfl⟩)

lemma isCompact_plug (j) : IsCompact (h.plugImage j) :=
    (h.placement j).compact.image g.chart.isOpenEmbedding_map.continuous
lemma shrinkable_plug (j) : Shrinkable (h.plugImage j) := (h.placement j).shrinkable_image _
lemma nontrivial_plug (j) : (h.plugImage j).Nontrivial :=
    (((PlugTemplate.core_non ..).mono (h.placement j).subset_plugImage).image
  g.chart.isOpenEmbedding_map.injective)
lemma exists_marker (j : h.perforatedBand.Index) : ∃ x ∈ (h.child j).wholeBand, IsMarker
    (h.plugImage j) h.boundaryPiece (h.child j).remainder x := by
  obtain ⟨x, hx, ⟨v, d⟩, k⟩ := (h.placement j).exists_boundary_point
  let e := g.chart.map
  have p : x.2 ∈ I.closedInterval := ⟨((h.placement j).t.lo.trans d.1).le, (d.2.trans (h.placement j).t.hi).le⟩
  refine ⟨e x, (h.entire_eq j).symm ▸ (mem_image_of_mem g.chart.map (show x ∈ _ from ⟨hx.1, p⟩)),
    maps_frontier k g.chart.isOpenEmbedding_map.toIsEmbedding, mem_image_of_mem _ (show x ∈ _ from ⟨h.perforatedBand.tori.boundary_subset_drilled _ v, p⟩),?_⟩
  intro k; unfold SubdivisionCell.remainder at k
  have m := g.chart.isOpenEmbedding_map.injective.mem_set_image.mp (subset_of_eq (TorusChart.then_region g.chart (h.perforatedBand.tori.charts j) (h.child j).subdivision.heightUnion) k :
    e x ∈ _)
  exact ((h.placement j).t.diff_eq_openInterval |>.symm ▸ d : x.2 ∈ I.closedInterval \ _).2 (subset_of_eq (IntervalSubdivision.when_some (h.placement j).t) (show x ∈ _ ×ˢ _ from m).2)
end PluggedBand
end
end GeometricTopology.TorusSubdivision

end

end OAI
