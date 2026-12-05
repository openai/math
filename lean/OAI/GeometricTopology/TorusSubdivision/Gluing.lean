module

public import OAI.GeometricTopology.TorusSubdivision.Compatibility

/-! Simultaneous gluing of the refinements in disjoint height intervals. -/

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section
variable {f : AttachingRegion → Prop} {p : SubdivisionStage f}

/-- Indices for gluing all the next flat patches. -/
abbrev BandIndex (p : SubdivisionStage f) := Σ i : p.Index, ↥((p.cells i).subdivision.intervals)
instance finite_heightIntervals (i : p.Index) : Finite (↥((p.cells i).subdivision.intervals)) :=
    (p.cells i).subdivision.finite
scoped instance : Finite (BandIndex p) := by unfold BandIndex; infer_instance

namespace BandIndex
variable (v : BandIndex p)
abbrev cell := p.cells v.1
abbrev interval : HeightInterval := v.2.val
lemma subset_heightUnion : v.interval.closedInterval ⊆ v.cell.subdivision.heightUnion := subset_iUnion₂ (s := fun j (_ : j ∈ v.cell.subdivision.intervals) => j.closedInterval) v.interval v.2.prop
abbrev band := v.cell.chart.region v.interval.closedInterval
lemma subset_remainder : v.band ⊆ v.cell.remainder := TorusChart.region_mono _ v.subset_heightUnion
variable (w : BandIndex p)
lemma disjoint (h : v ≠ w) : Disjoint v.band w.band := by
  rcases v with ⟨a, v⟩; rcases w with ⟨b, w⟩
  by_cases c : a = b
  · subst b; exact TorusChart.disjoint_of_disjoint_heights _ ((p.cells a).subdivision.disjoint v.prop w.prop (fun h' => h
      (by rw [Subtype.ext h'])))
  exact Disjoint.mono ((subset_remainder ⟨a, v⟩).trans SubdivisionCell.remainder_subset) ((subset_remainder ⟨b, w⟩).trans SubdivisionCell.remainder_subset) (p.disjoint_models c)
end BandIndex

/-- Packed simultaneous fermentation of plugs. -/
structure SimultaneousRefinement (p : SubdivisionStage f) (δ : p.Index → ℝ) where
  refinement (i : p.Index) : BandRefinement f (p.cells i).region (p.cells i).I (p.cells i).profile (p.cells i).subdivision (δ i)

namespace SimultaneousRefinement
variable {δ : p.Index → ℝ} (k : SimultaneousRefinement p δ) (i j : BandIndex p)
def pluggedBand : PluggedBand f i.cell (⋃₀ p.collapseSets) i.interval i.subset_heightUnion := {
  perforatedBand := (k.refinement i.1).band i.2
  template j := ((k.refinement i.1).band i.2).plugs j |>.some
  placements := Classical.choice (PlugTemplate.exists_disjointPlacements _ _ (s := (p.compatible i.1).finite_heights)) }

lemma face_apart (h : i ≠ j) : Disjoint (k.pluggedBand i).boundaryPiece
    (k.pluggedBand j).boundaryPiece :=
  Disjoint.mono (k.pluggedBand i).face_subset_band (k.pluggedBand j).face_subset_band (i.disjoint j h)

lemma patch_apart (h : i ≠ j) : Disjoint (k.pluggedBand i).perforatedBand.patch
    (k.pluggedBand j).perforatedBand.patch := by
  obtain ⟨a, i⟩ := i; obtain ⟨b, j⟩ := j; by_cases m : a = b
  · subst b; exact (k.refinement a).patches_disjoint (fun t => h (by rw [show i = j from t]))
  exact Disjoint.mono (k.pluggedBand ⟨a, i⟩).perforatedBand.patch_subset (k.pluggedBand ⟨b, j⟩).perforatedBand.patch_subset (p.regions_disjoint m)

include k in
theorem side_connect (s t : BandIndex p) : ((k.pluggedBand s).boundaryGraph).Agrees
    (k.pluggedBand t).boundaryGraph := by
 by_cases h : s = t; subst t; exact fun _ _ _ _ => (k.pluggedBand _).boundaryGraph.injective_iff
 intro x y z w v l; apply iff_of_false
 · rintro rfl; exact disjoint_left.mp (k.face_apart _ _ h) ((k.pluggedBand _).boundaryGraph.mem_source v) ((k.pluggedBand _).boundaryGraph.mem_source l)
 rintro rfl; exact disjoint_left.mp (k.patch_apart _ _ h) ((k.pluggedBand _).boundaryGraph.mem_target v) ((k.pluggedBand _).boundaryGraph.mem_target l)

abbrev modelPatches := ⋃ t : BandIndex p, (k.pluggedBand t).boundaryPiece
abbrev ambientPatches := ⋃ t : BandIndex p, (k.pluggedBand t).perforatedBand.patch
def patchGraph : CompactGraph k.modelPatches k.ambientPatches :=
  (CompactGraph.glueFamily (I := Set.univ) finite_univ (fun i => (k.pluggedBand i).boundaryGraph) (fun i _ j _ => k.side_connect i j)).cast
    (by simp [modelPatches]) (by simp [ambientPatches])
lemma link_r (x y) : k.patchGraph.rel x y ↔ ∃ i, (k.pluggedBand i).boundaryGraph.rel x y := by
  change (∃ i ∈ univ, _) ↔ _; simp
abbrev model := p.modelSet ∪ k.modelPatches
abbrev ambientUnion := p.ambientSet ∪ k.ambientPatches

def gluedGraph : CompactGraph k.model k.ambientUnion := p.identification.glueUnion k.patchGraph (by
  intro x y z w h b; obtain ⟨i, m⟩ := (k.link_r z w).1 b
  exact ((k.pluggedBand i).agrees (p.compatible i.1)).symm h m)
lemma enlarges : k.gluedGraph.Enlarges p.identification := fun _ h => Or.inl h
lemma extends_patch : k.gluedGraph.Enlarges (k.pluggedBand i).boundaryGraph := fun _x h => Or.inr ((k.link_r ..).2 ⟨i, h⟩)

lemma ambient_connected : IsConnected k.ambientUnion := by
 refine ⟨p.connected.nonempty.mono subset_union_left, ?_⟩; obtain ⟨x, v⟩ := p.connected.nonempty
 refine isPreconnected_of_forall x (fun y s => ?_)
 rcases s with s|s; exact ⟨p.ambientSet, subset_union_left, v, s, p.connected.2⟩
 obtain ⟨i, u⟩ := mem_iUnion.mp s; have T := (k.pluggedBand i).connected_patch (p.compatible i.1)
 exact ⟨_, union_subset_union_right p.ambientSet (subset_iUnion (fun i => (k.pluggedBand i).perforatedBand.patch) i), Or.inl v, Or.inr u,
   (p.connected.union T.2 T.1).isPreconnected⟩

/-- child bookkeeping. -/
abbrev ChildIndex := Σ i : BandIndex p, (k.pluggedBand i).perforatedBand.Index
scoped instance finite_childIndex : Finite k.ChildIndex := by unfold ChildIndex; infer_instance
variable (u v : k.ChildIndex)
abbrev childCell := (k.pluggedBand u.1).child u.2

lemma mass_sub : (k.childCell u).ball ⊆ interior u.1.cell.region.carrier :=
    (k.pluggedBand u.1).child_ball_subset u.2
lemma region_subset_interior : (k.childCell u).region.carrier ⊆ interior u.1.cell.region.carrier :=
  (k.childCell u).region_subset.trans (interior_subset.trans (k.mass_sub u))
lemma band_subset : (k.childCell u).wholeBand ⊆ u.1.band := (k.pluggedBand u.1).child_subset_band u.2
lemma balls_away (h : u ≠ v) : Disjoint (k.childCell u).ball (k.childCell v).ball := by
 obtain ⟨⟨a, i⟩, u⟩ := u; obtain ⟨⟨b, j⟩, v⟩ := v
 by_cases m : a = b
 · subst b; apply (k.refinement a).balls_disjoint (i:=⟨i,u⟩) (j:=⟨j,v⟩) -- binders?
   intro e; apply h; cases e; rfl
 exact Disjoint.mono ((k.mass_sub ⟨⟨a, i⟩, u⟩).trans (interior_subset.trans
      ((p.cells _).region_subset.trans interior_subset)))
    ((k.mass_sub ⟨⟨b, j⟩, v⟩).trans (interior_subset.trans ((p.cells _).region_subset.trans interior_subset))) (p.disjoint_balls m)

lemma children_disjoint (h : u ≠ v) : Disjoint (k.childCell u).wholeBand
    (k.childCell v).wholeBand := by
  by_cases w : u.1 = v.1
  · obtain ⟨b, i⟩ := u; obtain ⟨c, j⟩ := v; obtain rfl : b = c := w; exact (k.pluggedBand b).disjoint_childBands (fun t => h (by rw [show i = j from t]))
  exact Disjoint.mono (k.band_subset _) (k.band_subset _) (u.1.disjoint v.1 w)
lemma clears_model : Disjoint (k.childCell u).wholeBand p.modelSet := disjoint_left.mpr (fun _x h i =>
  disjoint_left.mp ((k.pluggedBand u.1).disjoint_parent_wall u.2) h ((p.compatible _).wall
    ⟨SubdivisionCell.remainder_subset (u.1.subset_remainder (k.band_subset u h)), i⟩))
lemma clears_r : Disjoint (k.childCell u).region.carrier p.ambientSet :=
    Disjoint.mono_left (k.region_subset_interior _) ((p.compatible _).interior_disjoint)
lemma identified_subset_boundary : (k.childCell u).identifiedPart k.model ⊆
    (k.childCell u).lateralBoundary := by
  rintro x ⟨t, q|q⟩
  · exact (disjoint_left.mp (k.clears_model u) t q).elim
  obtain ⟨i, v⟩ := mem_iUnion.mp q
  rcases eq_or_ne i u.1 with rfl|m; exact subset_of_eq ((k.pluggedBand u.1).openPart_eq_wall u.2) ⟨t, v⟩
  exact (disjoint_left.mp (i.disjoint u.1 m) ((k.pluggedBand i).face_subset_band v) (k.band_subset u t)).elim
lemma identified_subset_boundary' : Disjoint
    (interior (k.childCell u).region.carrier) k.ambientUnion := by
  apply disjoint_union_right.mpr; refine ⟨(k.clears_r u).mono_left interior_subset, disjoint_iUnion_right.mpr (fun i => ?_)⟩
  obtain ⟨⟨a, j⟩, u⟩ := u; obtain ⟨b, i⟩ := i
  by_cases f : a = b
  · subst b; rcases eq_or_ne i j with rfl|m
    · exact (k.pluggedBand ⟨a, i⟩).patch_disjoint_child u
    exact ((k.refinement a).patches_avoid_children j i m.symm u).mono_left interior_subset
  exact Disjoint.mono (interior_subset.trans ((k.region_subset_interior ⟨⟨a, j⟩, u⟩).trans interior_subset))
    (k.pluggedBand ⟨b, i⟩).perforatedBand.patch_subset (p.regions_disjoint f)
end SimultaneousRefinement
end
end GeometricTopology.TorusSubdivision

end

end OAI
