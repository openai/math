module

public import OAI.GeometricTopology.TorusSubdivision.Gluing

namespace OAI

@[expose] public section
namespace GeometricTopology.TorusSubdivision.SimultaneousRefinement
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section
variable {f : AttachingRegion → Prop} {p : SubdivisionStage f} {δ : p.Index → ℝ} (k : SimultaneousRefinement p δ)

abbrev plugImage (u : k.ChildIndex) := (k.pluggedBand u.1).plugImage u.2

lemma plug_subset_band (u : k.ChildIndex) : k.plugImage u ⊆ u.1.band :=
    (k.pluggedBand u.1).plug_subset u.2
lemma disjoint_plugs : Pairwise (Disjoint on k.plugImage) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  by_cases m : i = j; subst j; exact (k.pluggedBand i).plugs_disjoint (fun t => h (by rw [show u = v from t]))
  exact Disjoint.mono (k.plug_subset_band _) (k.plug_subset_band _) (i.disjoint j m)

abbrev newCollapseSets := p.collapseSets ∪ range k.plugImage

lemma union_newCollapseSets : ⋃₀ k.newCollapseSets = (⋃₀ p.collapseSets) ∪⋃ i, k.plugImage i :=
    sUnion_union ..

lemma fresh_thin (u : k.ChildIndex) :
    ((k.childCell u).previousHeights (⋃₀ k.newCollapseSets)).Finite := by
  let v := k.childCell u
  change (Prod.snd '' ((solid ×ˢ v.subdivision.heightUnion) ∩ (v.chart.map ⁻¹' ⋃₀ k.newCollapseSets))).Finite
  rw [k.union_newCollapseSets, preimage_union, preimage_iUnion, inter_union_distrib_left, inter_iUnion, image_union, image_iUnion]
  refine ((k.pluggedBand u.1).finite_previousHeights (p.compatible _) u.2).union (finite_iUnion (fun i => ?_))
  by_cases w : u.1 = i.1
  · obtain ⟨a, u⟩ := u; obtain ⟨b, i⟩ := i; obtain rfl : a = b := w; exact (k.pluggedBand a).finite_intersection_heights u i
  change (v.previousHeights (k.plugImage i)).Finite; rw [v.prev_empty]; exact finite_empty
  exact (u.1.disjoint i.1 w).mono (k.band_subset u) (k.plug_subset_band i)

lemma disjoint_newCollapseSets : k.newCollapseSets.Pairwise Disjoint := by
  rintro i (i|⟨u, rfl⟩) j (j|⟨v, rfl⟩) h;
  · exact p.disjoint_collapseSets i j h
  · exact ((k.pluggedBand _).plug_avoids v.2).symm.mono_left (subset_sUnion_of_mem i)
  · exact ((k.pluggedBand _).plug_avoids u.2).mono_right (subset_sUnion_of_mem j)
  exact k.disjoint_plugs (fun t => h (congrArg k.plugImage t))

lemma covered_by_children (x : CompactifiedSpace) (d : x ∉ k.model) : x ∈
    (⋃₀ k.newCollapseSets) ∨ x ∈ ⋃ i, (k.childCell i).wholeBand := by
  rw [k.union_newCollapseSets]; have s : x ∉ p.modelSet := mt Or.inl d
  rcases p.exact_cover s with a|a; exact Or.inl (.inl a)
  obtain ⟨i, a⟩ := mem_iUnion.mp a
  let g := p.cells i
  by_cases h : x ∈ g.remainder
  · obtain ⟨z, ⟨u, v⟩, m⟩ := h
    obtain ⟨j, d1, w⟩ := mem_iUnion₂.mp v
    let k0 : BandIndex p := ⟨i, j, d1⟩
    have B := (k.pluggedBand k0).band_cover (show x ∈ k0.band from ⟨z, ⟨u, w⟩, m⟩)
    obtain ⟨b, B⟩ := mem_iUnion.mp (B.resolve_left (fun b => d (Or.inr (mem_iUnion.mpr ⟨k0, b⟩))))
    exact Or.inr (mem_iUnion.mpr ⟨⟨k0, b⟩, B⟩)
  exact Or.inl (.inl ((p.compatible i).removed_subset ⟨a, h⟩))

lemma children_subset_remainder : (⋃ i, (k.childCell i).wholeBand) ⊆
    (⋃ i, (p.cells i).remainder) := iUnion_subset (fun i =>
    ((k.band_subset i).trans i.1.subset_remainder).trans (subset_iUnion (s := fun i => (p.cells i).remainder) i.1.1))

lemma exists_markers : ∀ g ∈ k.newCollapseSets, ∃ x, IsMarker g k.model
    (⋃ i, (k.childCell i).remainder) x := by
  rintro g (g|⟨u, rfl⟩)
  · obtain ⟨x, w, u, h⟩ := p.witness _ g
    exact ⟨x, w, Or.inl u, notMem_subset (subset_trans (iUnion_mono (fun i => SubdivisionCell.remainder_subset (g := k.childCell i))) k.children_subset_remainder) h⟩
  obtain ⟨x, w, d, b, h⟩ := (k.pluggedBand u.1).exists_marker u.2
  refine ⟨x, d, Or.inr (mem_iUnion.mpr ⟨u.1, b⟩), fun v => ?_⟩
  obtain ⟨v, i⟩ := mem_iUnion.mp v
  rcases eq_or_ne u v with rfl|v'
  · exact h i
  exact disjoint_left.mp (k.children_disjoint u v v') w (SubdivisionCell.remainder_subset i)

-- After split
def childCells : SubdivisionStage f := {
  modelSet := k.model
  ambientSet := k.ambientUnion
  identification := k.gluedGraph
  Index := k.ChildIndex
  cells := k.childCell
  collapseSets := k.newCollapseSets
  refinable i := (k.pluggedBand _).child_refinable i.2
  connected := k.ambient_connected
  exact_cover x p := k.covered_by_children x p
  compatible i := {
    boundary_match x y z m := (k.extends_patch i.1).maps ((k.pluggedBand i.1).identifies_child_boundary i.2 x y z m)
    wall := k.identified_subset_boundary i
    interior_disjoint := k.identified_subset_boundary' i
    removed_subset := ((k.pluggedBand i.1).removed_subset_plug i.2).trans (subset_sUnion_of_mem (show k.plugImage i ∈ k.newCollapseSets from Or.inr (mem_range_self _)))
    finite_heights := k.fresh_thin i }
  disjoint_models {_ _} h := k.children_disjoint _ _ h
  disjoint_balls {_ _} h := k.balls_away _ _ h
  disjoint_collapseSets := k.disjoint_newCollapseSets
  finite_collapseSets := p.finite_collapseSets.union (finite_range _)
  compact_collapseSets := by rintro g (u|⟨z, rfl⟩); exact p.compact_collapseSets _ u; exact (k.pluggedBand _).isCompact_plug z.2
  shrinkable := by rintro g (u|⟨z, rfl⟩); exact p.shrinkable _ u; exact (k.pluggedBand _).shrinkable_plug z.2
  nontrivial := by rintro g (u|⟨z, rfl⟩); exact p.nontrivial _ u; exact (k.pluggedBand _).nontrivial_plug z.2
  witness := k.exists_markers }
end
end GeometricTopology.TorusSubdivision.SimultaneousRefinement

end

end OAI
