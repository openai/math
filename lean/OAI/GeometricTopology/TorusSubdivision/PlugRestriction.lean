module

public import OAI.GeometricTopology.TorusSubdivision.InitialStage

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section

/-- One band's peel. -/
structure PluggedBand (f : AttachingRegion → Prop) (g : SubdivisionCell)
    (F : Set CompactifiedSpace) (p : HeightInterval)
    (i : p.closedInterval ⊆ g.subdivision.heightUnion) where
  perforatedBand : PerforatedBand g.region g.profile f p (i.trans g.subdivision.intervals_subset)
  template (i : perforatedBand.Index) : PlugTemplate perforatedBand.tori i
  placements : PlugTemplate.DisjointPlacements template p (g.previousHeights F)

namespace PluggedBand
variable {f : AttachingRegion → Prop} {g : SubdivisionCell} {F S V : Set CompactifiedSpace} {b : CompactGraph S V} (r : g.Compatible b F)
    {I : HeightInterval} {i : I.closedInterval ⊆ g.subdivision.heightUnion} (h : PluggedBand f g F I i)

abbrev boundaryPiece := g.chart.map '' (h.perforatedBand.tori.drilledTorus ×ˢ I.closedInterval)
def liftedPlacement := CompactGraph.ofInjection h.perforatedBand.identification.dom_compact g.chart.map g.chart.isOpenEmbedding_map.continuous.continuousOn (show g.chart.map '' _ = h.boundaryPiece from rfl) g.chart.isOpenEmbedding_map.injective.injOn

def boundaryGraph : CompactGraph h.boundaryPiece h.perforatedBand.patch :=
    h.liftedPlacement.symm.trans h.perforatedBand.identification

lemma graph_contains (x y) (t : h.perforatedBand.identification.rel x y) : h.boundaryGraph.rel
    (g.chart.map x) y :=
  ⟨x, (show h.liftedPlacement.rel x _ from by rw [liftedPlacement, CompactGraph.ofInjection_iff]; exact ⟨h.perforatedBand.identification.mem_source t, rfl⟩), t⟩
lemma identifies_parent_boundary (x y) (s) (t : s ∈ I.closedInterval) : h.boundaryGraph.rel
    (g.chart.map ((circlePoint x, y), s))
    (g.region.attachingMap (x, g.profile.disk y (g.subdivision.intervals_subset (i t)))) := h.graph_contains _ _ (h.perforatedBand.outer_boundary x y s t)

lemma face_subset_band : h.boundaryPiece ⊆ g.chart.region I.closedInterval :=
    image_mono (prod_mono_left h.perforatedBand.tori.floor_sub)

include r
lemma agrees : h.boundaryGraph.Agrees b := by
  intro x y v w t q; constructor
  · rintro rfl
    obtain ⟨s, h0⟩ : ∃ s, s ∈ solid ×ˢ I.closedInterval ∧ g.chart.map s = x := h.face_subset_band (h.boundaryGraph.mem_source t)
    obtain ⟨⟨l, m⟩, e⟩ := h0
    obtain ⟨u, ⟨f, p⟩, d⟩ := r.wall ⟨(TorusChart.region_mono _ (i.trans g.subdivision.intervals_subset)) (h.face_subset_band (h.boundaryGraph.mem_source t)), b.mem_source q⟩
    obtain rfl : u = s := g.chart.isOpenEmbedding_map.injective (d.trans e.symm)
    subst x; let z := boundaryEquivSphere.symm ⟨_, f.1⟩
    exact (h.boundaryGraph.unique_right t (h.identifies_parent_boundary z u.1.2 u.2 m)).trans (b.unique_right (r.boundary_match z u.1.2 u.2 p) q)
  rintro rfl
  obtain ⟨a, k, t', u, l⟩ := h.perforatedBand.frontier_subset ⟨h.boundaryGraph.mem_target t, disjoint_right.mp r.interior_disjoint (b.mem_target q)⟩
  subst y; exact (h.boundaryGraph.unique_left t (h.identifies_parent_boundary a k t' u)).trans (b.unique_left (r.boundary_match a k _ (g.subdivision.intervals_subset (i u))) q)

lemma connected_patch : IsConnected h.perforatedBand.patch ∧
    (V ∩ h.perforatedBand.patch).Nonempty := by
  let a := markedAngle
  exact ⟨isConnected_iff_connectedSpace.mpr (by
    have := isConnected_iff_connectedSpace.mp (h.perforatedBand.tori.floor_con.prod I.connected_interval)
    exact h.perforatedBand.identification.map.surjective.connectedSpace h.perforatedBand.identification.map.continuous), ⟨_,
    b.mem_target (r.boundary_match a a _ (g.subdivision.intervals_subset (i I.low))), h.boundaryGraph.mem_target (h.identifies_parent_boundary a a _ I.low)⟩⟩
omit r

abbrev placement (j : h.perforatedBand.Index) := h.placements.placement j

def child (j : h.perforatedBand.Index) : SubdivisionCell := {
  chart := g.chart.compose (h.perforatedBand.tori.charts j)
  I := I
  subdivision := some (h.placement j).t
  region := h.perforatedBand.child j
  profile := h.perforatedBand.profile j
  ball := (h.perforatedBand.childBall j).carrier
  coordinateBall := (h.perforatedBand.childBall j).coordinateBall
  region_subset := h.perforatedBand.child_subset j }

abbrev plugImage (j : h.perforatedBand.Index) := g.chart.map '' (h.placement j).plugImage

theorem child_refinable (j : h.perforatedBand.Index) : f (h.child j).region :=
    h.perforatedBand.refinable j

lemma identifies_child_boundary (j : h.perforatedBand.Index) (x y) (s)
    (t : s ∈ (h.child j).I.closedInterval) : h.boundaryGraph.rel
    ((h.child j).chart.map ((circlePoint x, y), s)) ((h.child j).region.attachingMap (x, (h.child j).profile.disk y t)) := h.graph_contains _ _ (h.perforatedBand.child_boundary j x y s t)
lemma patch_disjoint_child (j) : Disjoint
    (interior (h.child j).region.carrier) h.perforatedBand.patch :=
 (Set.disjoint_iff_inter_eq_empty.mpr (h.perforatedBand.interior_disjoint j)).symm

lemma child_ball_subset (j) : (h.child j).ball ⊆ interior g.region.carrier :=
    (h.perforatedBand.childBall j).subset_interior
lemma entire_eq (j) : (h.child j).wholeBand = g.chart.map ''
    ((h.perforatedBand.tori.charts j).solidImage ×ˢ I.closedInterval) := TorusChart.then_region ..
lemma child_subset_band (j) : (h.child j).wholeBand ⊆ g.chart.region I.closedInterval :=
    TorusChart.nested_region _ _ ((h.perforatedBand.tori.inside j).trans interior_subset)
lemma disjoint_childBands {x y} (p : x ≠ y) : Disjoint (h.child x).wholeBand
    (h.child y).wholeBand := TorusChart.disjoint_children _ _ (h.perforatedBand.tori.disjoint p)
lemma disjoint_parent_wall (j) : Disjoint (h.child j).wholeBand g.lateralBoundary :=
    TorusChart.child_disjoint_boundary _ _ (h.perforatedBand.tori.inside _)
lemma openPart_eq_wall (j) : (h.child j).identifiedPart h.boundaryPiece =
    (h.child j).lateralBoundary := by
  unfold SubdivisionCell.identifiedPart; rw [inter_comm, h.entire_eq, ← image_inter g.chart.isOpenEmbedding_map.injective]
  unfold SubdivisionCell.lateralBoundary; rw [prod_inter_prod, h.perforatedBand.tori.inter_drilled, inter_self]; exact (TorusChart.then_lip ..).symm

lemma band_cover : g.chart.region I.closedInterval ⊆ h.boundaryPiece ∪ ⋃ i,
    (h.child i).wholeBand := by
  rintro _ ⟨⟨x, y⟩, ⟨b, k⟩, rfl⟩; by_cases h' : x ∈ h.perforatedBand.tori.drilledTorus
  · exact Or.inl (mem_image_of_mem _ (show (x, y) ∈ _ from ⟨h', k⟩))
  obtain ⟨j, t⟩ := mem_iUnion.mp (show x ∈⋃ i, interior (h.perforatedBand.tori.charts i).solidImage from Classical.byContradiction fun t => h' ⟨b, t⟩)
  exact Or.inr (mem_iUnion.mpr ⟨j, subset_of_eq (h.entire_eq j).symm (mem_image_of_mem g.chart.map (show (x, y) ∈ _ ×ˢ _ from ⟨interior_subset t, k⟩))⟩)

lemma removed_subset_plug (j) : (h.child j).wholeBand \ (h.child j).remainder ⊆ h.plugImage j := by
  unfold SubdivisionCell.wholeBand SubdivisionCell.remainder; rw [← image_sdiff (h.child j).chart.isOpenEmbedding_map.injective]
  intro z e; obtain ⟨x, ⟨⟨b0, r⟩, k⟩, rfl⟩ := e
  refine ⟨((h.perforatedBand.tori.charts j).e x.1, x.2), (h.placement j).subset_plugImage ⟨mem_image_of_mem _ b0,?_⟩, rfl⟩
  change x.2 ∈ I.closedInterval at r; apply Ioo_subset_Icc_self
  change x.2 ∈ (h.placement j).t.q.openInterval
  rw [← (h.placement j).t.diff_eq_openInterval]; exact ⟨r, fun t => k ⟨b0, (show x.2 ∈ (h.child j).subdivision.heightUnion from by
    rw [show (h.child j).subdivision.heightUnion = _ from IntervalSubdivision.when_some (h.placement j).t]; exact t)⟩⟩

lemma plug_subset (j) : h.plugImage j ⊆ g.chart.region I.closedInterval := by
  refine image_mono fun x t => ⟨interior_subset ((h.placement j).case_of x t), Ioo_subset_Icc_self ?_⟩
  exact (h.placements.heights_avoid j (mem_image_of_mem Prod.snd t)).1

lemma plug_avoids (j) : Disjoint (h.plugImage j) F := by
  refine disjoint_left.mpr ?_; rintro _ ⟨x, t, rfl⟩ f
  have s := h.placements.heights_avoid j (mem_image_of_mem Prod.snd t)
  exact s.2 (mem_image_of_mem _ (show x ∈ (solid ×ˢ g.subdivision.heightUnion) ∩ (g.chart.map ⁻¹' F) from
    ⟨⟨interior_subset ((h.placement j).case_of _ t), i (Ioo_subset_Icc_self s.1)⟩, f⟩))

lemma plugs_disjoint : Pairwise (Disjoint on h.plugImage) := fun _i _j k => disjoint_image_of_injective g.chart.isOpenEmbedding_map.injective
  (disjoint_left.mpr fun _a t b => disjoint_left.mp (h.placements.disjoint_heights k) (mem_image_of_mem Prod.snd t) (mem_image_of_mem Prod.snd b))

end PluggedBand
end
end GeometricTopology.TorusSubdivision

end

end OAI
