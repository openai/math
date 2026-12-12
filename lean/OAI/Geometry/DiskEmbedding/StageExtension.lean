import OAI.Geometry.DiskEmbedding.Replication

/-!
Glue the new torus patches to the current partial identification. The next stage preserves the
old graph, adds disjoint plugs and confines each child to the corresponding parent region.
-/

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

structure PatchExtension (f : FramedRegion→ Prop) (g : RegionPair) (F : Set ModelSphere)
    (p : HeightInterval) (i : p.full ⊆ g.split.remainder) where
  data : PatchData g.framedRegion g.radius f p (i.trans g.split.remainder_subset)
  plug (i : data.Index) : TorusPlug data.tori i
  placements : TorusPlug.DisjointPlacements plug p (g.occupiedHeights F)

namespace PatchExtension
variable {f : FramedRegion→ Prop} {g : RegionPair} {F S V : Set ModelSphere}
  {b : Topology.CompactGraph S V} (r : g.Compatible b F)
    {I : HeightInterval} {i : I.full ⊆ g.split.remainder} (h : PatchExtension f g F I i)

abbrev modelPatch := g.embedding.map '' (h.data.tori.complement ×ˢ I.full)

private def chartGraph :=
  Topology.CompactGraph.ofContinuousOn h.data.graph.dom_compact g.embedding.map
    g.embedding.map_openEmbedding.continuous.continuousOn (show g.embedding.map '' _ =
      h.modelPatch from rfl) g.embedding.map_openEmbedding.injective.injOn

def patchGraph : Topology.CompactGraph h.modelPatch h.data.patch :=
  h.chartGraph.symm.trans h.data.graph

lemma patchGraph_rel (x y) (t : h.data.graph.rel x y) : h.patchGraph.rel (g.embedding.map x) y :=
  ⟨x, (show h.chartGraph.rel x _ from by rw [chartGraph, Topology.CompactGraph.ofContinuousOn_rel]; exact ⟨h.data.graph.mem_dom t, rfl⟩), t⟩

lemma outer_marking (x y) (s) (t : s ∈ I.full) :
    h.patchGraph.rel (g.embedding.map ((circleVec x, y), s))
    (g.framedRegion.attachingMap (x, g.radius.disk y (g.split.remainder_subset (i t)))) :=
      h.patchGraph_rel _ _ (h.data.outer_marking x y s t)

lemma modelPatch_subset : h.modelPatch ⊆ g.embedding.region I.full :=
  image_mono (prod_mono_left h.data.tori.complement_subset)

include r
lemma agrees : h.patchGraph.Agrees b := by
  intro x y v w t q; constructor
  · rintro rfl
    obtain ⟨s, h0⟩ : ∃ s, s ∈ solidTorus ×ˢ I.full ∧ g.embedding.map s = x :=
      h.modelPatch_subset (h.patchGraph.mem_dom t)
    obtain ⟨⟨l, m⟩, e⟩ := h0
    obtain ⟨u, ⟨f, p⟩, d⟩ :=
      r.overlap_subset_side ⟨(TorusEmbedding.region_mono _ (i.trans g.split.remainder_subset))
          (h.modelPatch_subset (h.patchGraph.mem_dom t)), b.mem_dom q⟩
    obtain rfl : u = s := g.embedding.map_openEmbedding.injective (d.trans e.symm)
    subst x; let z := squareSphereHomeo.symm ⟨_, f.1⟩
    exact (h.patchGraph.right_unique t (h.outer_marking z u.1.2 u.2 m)).trans
      (b.right_unique (r.marking z u.1.2 u.2 p) q)
  rintro rfl
  obtain ⟨a, k, t', u, l⟩ :=
    h.data.outer_contact ⟨h.patchGraph.mem_ran t, disjoint_right.mp r.interior_disjoint
        (b.mem_ran q)⟩
  subst y; exact (h.patchGraph.left_unique t (h.outer_marking a k t' u)).trans (b.left_unique (r.marking a k _ (g.split.remainder_subset (i u))) q)

lemma connected_meets : IsConnected h.data.patch ∧ (V∩h.data.patch).Nonempty := by
  let a := basepoint
  exact ⟨isConnected_iff_connectedSpace.mpr (by
    have :=
      isConnected_iff_connectedSpace.mp (h.data.tori.connected_complement.prod I.connected_full)
    exact h.data.graph.map.surjective.connectedSpace h.data.graph.map.continuous), ⟨_,
    b.mem_ran (r.marking a a _ (g.split.remainder_subset (i I.left_mem))), h.patchGraph.mem_ran (h.outer_marking a a _ I.left_mem)⟩⟩
omit r

abbrev placedPlug (j : h.data.Index) := h.placements.placement j

def child (j : h.data.Index) : RegionPair := {
  embedding := g.embedding.comp (h.data.tori.embedding j)
  interval := I
  split := some (h.placedPlug j).gap
  framedRegion := h.data.child j
  radius := h.data.childRadius j
  ball := (h.data.childBall j).carrier
  isChartBall := (h.data.childBall j).isChartBall
  subset_interior := h.data.child_subset_interior j }

abbrev plugImage (j : h.data.Index) := g.embedding.map '' (h.placedPlug j).image

theorem child_valid (j : h.data.Index) : f (h.child j).framedRegion := h.data.child_valid j

lemma inner_marking (j : h.data.Index) (x y) (s) (t : s ∈ (h.child j).interval.full) :
    h.patchGraph.rel
    ((h.child j).embedding.map ((circleVec x, y), s)) ((h.child j).framedRegion.attachingMap
        (x, (h.child j).radius.disk y t)) := h.patchGraph_rel _ _ (h.data.inner_marking j x y s t)

lemma disjoint_child_interior (j) :
    Disjoint (interior (h.child j).framedRegion.carrier) h.data.patch :=
 (Set.disjoint_iff_inter_eq_empty.mpr (h.data.avoids_child_interior j)).symm

lemma childBall_subset (j) : (h.child j).ball ⊆ interior g.framedRegion.carrier :=
  (h.data.childBall j).subset_interior

lemma child_region (j) :
    (h.child j).modelRegion = g.embedding.map '' ((h.data.tori.embedding j).solid ×ˢ I.full) :=
  TorusEmbedding.comp_region ..

lemma child_subset (j) : (h.child j).modelRegion ⊆ g.embedding.region I.full :=
  TorusEmbedding.comp_region_subset _ _ ((h.data.tori.inside j).trans interior_subset)

lemma children_disjoint {x y} (p : x ≠ y) :
    Disjoint (h.child x).modelRegion (h.child y).modelRegion :=
  TorusEmbedding.disjoint_comp _ _ (h.data.tori.disjoint p)

lemma disjoint_outer_side (j) : Disjoint (h.child j).modelRegion g.side :=
  TorusEmbedding.disjoint_outer_side _ _ (h.data.tori.inside _)

lemma overlap_eq_side (j) : (h.child j).overlap h.modelPatch = (h.child j).side := by
  unfold RegionPair.overlap; rw [inter_comm, h.child_region, ← image_inter g.embedding.map_openEmbedding.injective]
  unfold RegionPair.side; rw [prod_inter_prod, h.data.tori.inter_solid, inter_self]; exact (TorusEmbedding.comp_side ..).symm

lemma cover_region : g.embedding.region I.full ⊆ h.modelPatch ∪ ⋃ i, (h.child i).modelRegion := by
  rintro _ ⟨⟨x, y⟩, ⟨b, k⟩, rfl⟩; by_cases h' : x ∈ h.data.tori.complement
  · exact Or.inl (mem_image_of_mem _ (show (x, y) ∈ _ from ⟨h', k⟩))
  obtain ⟨j, t⟩ :=
    mem_iUnion.mp (show x∈⋃ i, interior (h.data.tori.embedding
          i).solid from Classical.byContradiction fun t => h' ⟨b, t⟩)
  exact Or.inr (mem_iUnion.mpr ⟨j, subset_of_eq (h.child_region j).symm
        (mem_image_of_mem g.embedding.map (show (x, y) ∈ _ ×ˢ _ from ⟨interior_subset t, k⟩))⟩)

lemma covers_gap (j) : (h.child j).modelRegion \ (h.child j).remainder ⊆ h.plugImage j := by
  unfold RegionPair.modelRegion RegionPair.remainder; rw [← image_sdiff (h.child j).embedding.map_openEmbedding.injective]
  intro z e; obtain ⟨x, ⟨⟨b0, r⟩, k⟩, rfl⟩ := e
  refine ⟨((h.data.tori.embedding j).e x.1, x.2), (h.placedPlug j).contains_core
      ⟨mem_image_of_mem _ b0, ?_⟩, rfl⟩
  change x.2 ∈ I.full at r; apply Ioo_subset_Icc_self
  change x.2 ∈ (h.placedPlug j).gap.interval.inner
  rw [← (h.placedPlug j).gap.complement_bands]; exact ⟨r, fun t => k ⟨b0, (show x.2 ∈ (h.child j).split.remainder from by
    rw [show (h.child j).split.remainder = _ from Split.remainder_some (h.placedPlug j).gap]; exact t)⟩⟩

lemma plug_subset (j) : h.plugImage j ⊆ g.embedding.region I.full := by
  refine image_mono fun x t => ⟨interior_subset ((h.placedPlug j).inside_solid x t),
      Ioo_subset_Icc_self ?_⟩
  exact (h.placements.avoids_heights j (mem_image_of_mem Prod.snd t)).1

lemma disjoint_old (j) : Disjoint (h.plugImage j) F := by
  refine disjoint_left.mpr ?_; rintro _ ⟨x, t, rfl⟩ f
  have s := h.placements.avoids_heights j (mem_image_of_mem Prod.snd t)
  exact s.2 (mem_image_of_mem _ (show x ∈ (solidTorus ×ˢ g.split.remainder)∩(g.embedding.map ⁻¹'
          F) from
    ⟨⟨interior_subset ((h.placedPlug j).inside_solid _ t), i (Ioo_subset_Icc_self s.1)⟩, f⟩))

lemma disjoint_plugs : Pairwise (Disjoint on h.plugImage) :=
  fun _i _j k => disjoint_image_of_injective g.embedding.map_openEmbedding.injective
  (disjoint_left.mpr fun _a t b => disjoint_left.mp (h.placements.disjoint_heights k)
      (mem_image_of_mem Prod.snd t) (mem_image_of_mem Prod.snd b))

end PatchExtension

end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section
namespace RegionPair

lemma occupiedHeights_empty (g : RegionPair) {F : Set ModelSphere} (p : Disjoint g.modelRegion F) :
    g.occupiedHeights F=∅ := by
  apply eq_empty_iff_forall_notMem.mpr; rintro x ⟨y, ⟨t, h⟩, rfl⟩
  exact disjoint_left.mp p (remainder_subset (g := g) (mem_image_of_mem g.embedding.map t)) h

end RegionPair

namespace PatchExtension
variable {f : FramedRegion→ Prop} {g : RegionPair} {F S V : Set ModelSphere}
  {b : Topology.CompactGraph S V} (r : g.Compatible b F)
    {I : HeightInterval} {i : I.full ⊆ g.split.remainder} (h : PatchExtension f g F I i)
include r
lemma finite_old_heights (k : h.data.Index) : ((h.child k).occupiedHeights F).Finite := by
  refine r.finite_heights.subset ?_; rintro s ⟨x, ⟨m, t⟩, rfl⟩
  let f := (h.data.tori.embedding k).e; refine ⟨(f x.1, x.2), ⟨?_, t⟩, rfl⟩
  exact ⟨interior_subset (h.data.tori.inside _ (mem_image_of_mem _ m.1)),
      i ((h.child k).split.remainder_subset m.2)⟩
omit r

lemma finite_plug_heights (a k : h.data.Index) :
    ((h.child a).occupiedHeights (h.plugImage k)).Finite := by
  classical
  let p : HeightInterval.Gap I := (h.placedPlug a).gap
  refine ((((h.placedPlug k).controls_heights a).insert p.interval.left).insert
      p.interval.right).subset ?_
  rintro l ⟨x, ⟨m, w⟩, rfl⟩
  let z := ((h.data.tori.embedding a).e x.1, x.2)
  have b : z ∈ (h.placedPlug k).image := g.embedding.map_openEmbedding.injective.mem_set_image.mp w
  by_cases v : z ∈ (h.placedPlug k).core
  · obtain u : a = k :=
      Classical.byContradiction (fun f => disjoint_left.mp (h.data.tori.disjoint f)
      (show z.1 ∈ (h.data.tori.embedding a).solid from mem_image_of_mem _ m.1) v.1)
    subst k; have k : x.2 ∈ p.interval.full := v.2; have v : x.2 ∈ p.leftBand.full∪ p.rightBand.full := subset_of_eq (Split.remainder_some p) m.2
    rcases v with d|d
    · exact Or.inr (Or.inl (le_antisymm d.2 k.1))
    exact Or.inl (le_antisymm k.2 d.1)
  exact Or.inr (Or.inr ⟨z, ⟨⟨mem_image_of_mem _ m.1, mem_univ _⟩, b, v⟩, rfl⟩)

lemma compact_plug (j) : IsCompact (h.plugImage j) :=
  (h.placedPlug j).compact.image g.embedding.map_openEmbedding.continuous

lemma shrinkable_plug (j) : Shrinkable (h.plugImage j) := (h.placedPlug j).shrinkable_image _

lemma plug_nontrivial (j) : (h.plugImage j).Nontrivial :=
  (((TorusPlug.core_nontrivial ..).mono (h.placedPlug j).contains_core).image
  g.embedding.map_openEmbedding.injective)

lemma frontier_witness (j : h.data.Index) :
    ∃ x ∈ (h.child j).modelRegion, IsFrontierWitness (h.plugImage j) h.modelPatch
      (h.child j).remainder x := by
  obtain ⟨x, hx, ⟨v, d⟩, k⟩ := (h.placedPlug j).boundary_contact
  let e := g.embedding.map
  have p : x.2 ∈ I.full :=
    ⟨((h.placedPlug j).gap.lo.trans d.1).le, (d.2.trans (h.placedPlug j).gap.hi).le⟩
  refine ⟨e x, (h.child_region j).symm ▸ (mem_image_of_mem g.embedding.map
        (show x ∈ _ from ⟨hx.1, p⟩)),
    map_frontier k g.embedding.map_openEmbedding.toIsEmbedding, mem_image_of_mem _ (show x ∈ _ from ⟨h.data.tori.inner_subset _ v, p⟩), ?_⟩
  intro k; unfold RegionPair.remainder at k
  have m :=
    g.embedding.map_openEmbedding.injective.mem_set_image.mp
      (subset_of_eq (TorusEmbedding.comp_region g.embedding (h.data.tori.embedding j)
          (h.child j).split.remainder) k :
    e x ∈ _)
  exact ((h.placedPlug j).gap.complement_bands |>.symm ▸ d : x.2 ∈ I.full \ _).2
    (subset_of_eq (Split.remainder_some (h.placedPlug j).gap) (show x ∈ _ ×ˢ _ from m).2)

end PatchExtension
end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section
variable {f : FramedRegion → Prop} {p : PartialIdentification f}

/-- The index of a region together with one of its height bands. -/
abbrev BandIndex (p : PartialIdentification f) := Σ i : p.Index, ↥((p.regions i).split.bands)

private instance finite_bandIndex (i : p.Index) : Finite (↥((p.regions i).split.bands)) :=
  (p.regions i).split.finite
scoped instance : Finite (BandIndex p) := by unfold BandIndex; infer_instance

namespace BandIndex
variable (v : BandIndex p)

abbrev parent := p.regions v.1

abbrev interval : HeightInterval := v.2.val

lemma interval_subset : v.interval.full ⊆ v.parent.split.remainder :=
  subset_iUnion₂ (s := fun j (_ : j ∈ v.parent.split.bands) => j.full) v.interval v.2.prop

abbrev region := v.parent.embedding.region v.interval.full

lemma subset_remainder : v.region ⊆ v.parent.remainder :=
  TorusEmbedding.region_mono _ v.interval_subset

variable (w : BandIndex p)

lemma disjoint (h : v ≠ w) : Disjoint v.region w.region := by
  rcases v with ⟨a, v⟩; rcases w with ⟨b, w⟩
  by_cases c : a = b
  · subst b; exact TorusEmbedding.disjoint_heights _ ((p.regions a).split.disjoint v.prop w.prop (fun h' => h
      (by rw [Subtype.ext h'])))
  exact Disjoint.mono ((subset_remainder ⟨a, v⟩).trans RegionPair.remainder_subset)
    ((subset_remainder ⟨b, w⟩).trans RegionPair.remainder_subset) (p.disjoint_regions c)

end BandIndex

structure StageExtension (p : PartialIdentification f) (δ : p.Index → ℝ) where
  refinement (i : p.Index) : Refinement f (p.regions i).framedRegion (p.regions i).interval (p.regions i).radius (p.regions i).split (δ i)

namespace StageExtension
variable {δ : p.Index → ℝ} (k : StageExtension p δ) (i j : BandIndex p)

def extendPatch : PatchExtension f i.parent (⋃₀ p.collapsedSets) i.interval i.interval_subset := {
  data := (k.refinement i.1).patchData i.2
  plug j := ((k.refinement i.1).patchData i.2).plugs j |>.some
  placements := Classical.choice (TorusPlug.exists_disjointPlacements _ _ (s := (p.compatible i.1).finite_heights)) }

lemma disjoint_model_patches (h : i ≠ j) :
    Disjoint (k.extendPatch i).modelPatch (k.extendPatch j).modelPatch :=
  Disjoint.mono (k.extendPatch i).modelPatch_subset (k.extendPatch j).modelPatch_subset
    (i.disjoint j h)

lemma disjoint_patches (h : i ≠ j) :
    Disjoint (k.extendPatch i).data.patch (k.extendPatch j).data.patch := by
  obtain ⟨a, i⟩ := i; obtain ⟨b, j⟩ := j; by_cases m : a = b
  · subst b; exact (k.refinement a).patches_disjoint (fun t => h (by rw [show i = j from t]))
  exact Disjoint.mono (k.extendPatch ⟨a, i⟩).data.subset_carrier
    (k.extendPatch ⟨b, j⟩).data.subset_carrier (p.disjoint_carriers m)

include k in
private theorem graphs_agree (s t : BandIndex p) :
    ((k.extendPatch s).patchGraph).Agrees (k.extendPatch t).patchGraph := by
 by_cases h : s = t; subst t; exact fun _ _ _ _ => (k.extendPatch _).patchGraph.eq_iff
 intro x y z w v l; apply iff_of_false
 · rintro rfl; exact disjoint_left.mp (k.disjoint_model_patches _ _ h) ((k.extendPatch _).patchGraph.mem_dom v) ((k.extendPatch _).patchGraph.mem_dom l)
 rintro rfl; exact disjoint_left.mp (k.disjoint_patches _ _ h) ((k.extendPatch _).patchGraph.mem_ran v) ((k.extendPatch _).patchGraph.mem_ran l)

abbrev modelPatches := ⋃ t : BandIndex p, (k.extendPatch t).modelPatch

abbrev targetPatches := ⋃ t : BandIndex p, (k.extendPatch t).data.patch

def patchGraph : Topology.CompactGraph k.modelPatches k.targetPatches :=
  (Topology.CompactGraph.finiteUnion (I := Set.univ) finite_univ
      (fun i => (k.extendPatch i).patchGraph) (fun i _ j _ => k.graphs_agree i j)).cast
    (by simp [modelPatches]) (by simp [targetPatches])

lemma patchGraph_rel (x y) : k.patchGraph.rel x y ↔ ∃ i, (k.extendPatch i).patchGraph.rel x y := by
  change (∃ i ∈ univ, _) ↔ _; simp

abbrev source := p.source ∪ k.modelPatches

abbrev target := p.target ∪ k.targetPatches

def graph : Topology.CompactGraph k.source k.target := p.graph.paste k.patchGraph (by
  intro x y z w h b; obtain ⟨i, m⟩ := (k.patchGraph_rel z w).1 b
  exact ((k.extendPatch i).agrees (p.compatible i.1)).symm h m)

lemma enlarges : k.graph.Enlarges p.graph := fun _ h => Or.inl h

lemma extends_patch : k.graph.Enlarges (k.extendPatch i).patchGraph :=
  fun _x h => Or.inr ((k.patchGraph_rel ..).2 ⟨i, h⟩)

lemma connected_target : IsConnected k.target := by
 refine ⟨p.connected_target.nonempty.mono subset_union_left, ?_⟩; obtain ⟨x, v⟩ := p.connected_target.nonempty
 refine isPreconnected_of_forall x (fun y s => ?_)
 rcases s with s|s; exact ⟨p.target, subset_union_left,v,s,p.connected_target.2⟩
 obtain ⟨i, u⟩ := mem_iUnion.mp s; have T := (k.extendPatch i).connected_meets (p.compatible i.1)
 exact ⟨_, union_subset_union_right p.target (subset_iUnion (fun i => (k.extendPatch i).data.patch)
       i), Or.inl v, Or.inr u,
   (p.connected_target.union T.2 T.1).isPreconnected⟩

abbrev ChildIndex := Σ i : BandIndex p, (k.extendPatch i).data.Index
scoped instance finite_childIndex : Finite k.ChildIndex := by unfold ChildIndex; infer_instance
variable (u v : k.ChildIndex)

abbrev child := (k.extendPatch u.1).child u.2

lemma childBall_subset : (k.child u).ball ⊆ interior u.1.parent.framedRegion.carrier :=
  (k.extendPatch u.1).childBall_subset u.2

lemma childCarrier_subset :
    (k.child u).framedRegion.carrier ⊆ interior u.1.parent.framedRegion.carrier :=
  (k.child u).subset_interior.trans (interior_subset.trans (k.childBall_subset u))

lemma childRegion_subset : (k.child u).modelRegion ⊆ u.1.region :=
  (k.extendPatch u.1).child_subset u.2

lemma disjoint_balls (h : u ≠ v) : Disjoint (k.child u).ball (k.child v).ball := by
 obtain ⟨⟨a, i⟩, u⟩ := u; obtain ⟨⟨b, j⟩, v⟩ := v
 by_cases m : a = b
 · subst b; apply (k.refinement a).balls_disjoint (i := ⟨i, u⟩) (j := ⟨j, v⟩)
   intro e; apply h; cases e; rfl
 exact Disjoint.mono ((k.childBall_subset ⟨⟨a, i⟩, u⟩).trans (interior_subset.trans
      ((p.regions _).subset_interior.trans interior_subset)))
    ((k.childBall_subset ⟨⟨b, j⟩, v⟩).trans (interior_subset.trans ((p.regions _).subset_interior.trans interior_subset))) (p.disjoint_balls m)

lemma disjoint_children (h : u ≠ v) : Disjoint (k.child u).modelRegion (k.child v).modelRegion := by
  by_cases w : u.1 = v.1
  · obtain ⟨b, i⟩ := u; obtain ⟨c, j⟩ := v; obtain rfl : b = c := w; exact (k.extendPatch b).children_disjoint (fun t => h (by rw [show i = j from t]))
  exact Disjoint.mono (k.childRegion_subset _) (k.childRegion_subset _) (u.1.disjoint v.1 w)

lemma avoids_source : Disjoint (k.child u).modelRegion p.source := disjoint_left.mpr (fun _x h i =>
  disjoint_left.mp ((k.extendPatch u.1).disjoint_outer_side u.2) h
    ((p.compatible _).overlap_subset_side
    ⟨RegionPair.remainder_subset (u.1.subset_remainder (k.childRegion_subset u h)), i⟩))

lemma avoids_target : Disjoint (k.child u).framedRegion.carrier p.target :=
  Disjoint.mono_left (k.childCarrier_subset _) ((p.compatible _).interior_disjoint)

lemma overlap_subset_side : (k.child u).overlap k.source ⊆ (k.child u).side := by
  rintro x ⟨t,q|q⟩
  · exact (disjoint_left.mp (k.avoids_source u) t q).elim
  obtain ⟨i, v⟩ := mem_iUnion.mp q
  rcases eq_or_ne i u.1 with rfl|m; exact subset_of_eq ((k.extendPatch u.1).overlap_eq_side u.2) ⟨t,v⟩
  exact (disjoint_left.mp (i.disjoint u.1 m) ((k.extendPatch i).modelPatch_subset v)
      (k.childRegion_subset u t)).elim

lemma disjoint_interior_target : Disjoint (interior (k.child u).framedRegion.carrier) k.target := by
  apply disjoint_union_right.mpr; refine ⟨(k.avoids_target u).mono_left interior_subset, disjoint_iUnion_right.mpr (fun i => ?_)⟩
  obtain ⟨⟨a, j⟩, u⟩ := u; obtain ⟨b, i⟩ := i
  by_cases f : a = b
  · subst b; rcases eq_or_ne i j with rfl|m
    · exact (k.extendPatch ⟨a, i⟩).disjoint_child_interior u
    exact ((k.refinement a).children_avoid_patches j i m.symm u).mono_left interior_subset
  exact Disjoint.mono (interior_subset.trans ((k.childCarrier_subset ⟨⟨a, j⟩, u⟩).trans
        interior_subset))
    (k.extendPatch ⟨b, i⟩).data.subset_carrier (p.disjoint_carriers f)

end StageExtension
end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication.StageExtension

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section
variable {f : FramedRegion→ Prop} {p : PartialIdentification f} {δ : p.Index → ℝ}
  (k : StageExtension p δ)

abbrev plugImage (u : k.ChildIndex) := (k.extendPatch u.1).plugImage u.2

lemma plug_subset (u : k.ChildIndex) : k.plugImage u ⊆ u.1.region :=
  (k.extendPatch u.1).plug_subset u.2

lemma disjoint_plugs : Pairwise (Disjoint on k.plugImage) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  by_cases m : i = j; subst j; exact (k.extendPatch i).disjoint_plugs (fun t => h (by rw [show u = v from t]))
  exact Disjoint.mono (k.plug_subset _) (k.plug_subset _) (i.disjoint j m)

abbrev collapsedSets := p.collapsedSets∪ range k.plugImage

lemma union_collapsedSets : ⋃₀ k.collapsedSets = (⋃₀ p.collapsedSets)∪⋃ i, k.plugImage i :=
  sUnion_union ..

lemma finite_heights (u : k.ChildIndex) :
    ((k.child u).occupiedHeights (⋃₀ k.collapsedSets)).Finite := by
  let v := k.child u
  change (Prod.snd '' ((solidTorus ×ˢ v.split.remainder) ∩
        (v.embedding.map ⁻¹' ⋃₀ k.collapsedSets))).Finite
  rw [k.union_collapsedSets, preimage_union, preimage_iUnion, inter_union_distrib_left,
      inter_iUnion, image_union, image_iUnion]
  refine ((k.extendPatch u.1).finite_old_heights (p.compatible _) u.2).union
    (finite_iUnion (fun i => ?_))
  by_cases w : u.1 = i.1
  · obtain ⟨a, u⟩ := u; obtain ⟨b, i⟩ := i; obtain rfl : a = b := w; exact (k.extendPatch a).finite_plug_heights u i
  change (v.occupiedHeights (k.plugImage i)).Finite; rw [v.occupiedHeights_empty]; exact finite_empty
  exact (u.1.disjoint i.1 w).mono (k.childRegion_subset u) (k.plug_subset i)

lemma disjoint_collapsedSets : k.collapsedSets.Pairwise Disjoint := by
  rintro i (i|⟨u,rfl⟩) j (j|⟨v,rfl⟩) h;
  · exact p.disjoint_collapsedSets i j h
  · exact ((k.extendPatch _).disjoint_old v.2).symm.mono_left (subset_sUnion_of_mem i)
  · exact ((k.extendPatch _).disjoint_old u.2).mono_right (subset_sUnion_of_mem j)
  exact k.disjoint_plugs (fun t => h (congrArg k.plugImage t))

lemma cover_compl (x : ModelSphere) (d : x ∉ k.source) :
    x ∈ (⋃₀ k.collapsedSets) ∨ x ∈ ⋃ i, (k.child i).modelRegion := by
  rw [k.union_collapsedSets]; have s : x ∉ p.source := mt Or.inl d
  rcases p.exact_cover s with a|a; exact Or.inl (.inl a)
  obtain ⟨i, a⟩ := mem_iUnion.mp a
  let g := p.regions i
  by_cases h : x ∈ g.remainder
  · obtain ⟨z, ⟨u, v⟩, m⟩ := h
    obtain ⟨j, d1, w⟩ := mem_iUnion₂.mp v
    let k0 : BandIndex p := ⟨i, j, d1⟩
    have B := (k.extendPatch k0).cover_region (show x ∈ k0.region from ⟨z, ⟨u, w⟩, m⟩)
    obtain ⟨b, B⟩ := mem_iUnion.mp (B.resolve_left (fun b => d (Or.inr (mem_iUnion.mpr ⟨k0, b⟩))))
    exact Or.inr (mem_iUnion.mpr ⟨⟨k0, b⟩, B⟩)
  exact Or.inl (.inl ((p.compatible i).covers_gap ⟨a, h⟩))

lemma children_subset : (⋃ i, (k.child i).modelRegion) ⊆ (⋃ i, (p.regions i).remainder) :=
  iUnion_subset (fun i =>
    ((k.childRegion_subset i).trans i.1.subset_remainder).trans (subset_iUnion (s := fun i => (p.regions i).remainder) i.1.1))

lemma frontier_witness :
    ∀ g ∈ k.collapsedSets, ∃ x, IsFrontierWitness g k.source (⋃ i, (k.child i).remainder) x := by
  rintro g (g|⟨u,rfl⟩)
  · obtain ⟨x, w, u, h⟩ := p.witness _ g
    exact ⟨x, w, Or.inl u, notMem_subset (subset_trans
          (iUnion_mono (fun i => RegionPair.remainder_subset (g := k.child i))) k.children_subset)
        h⟩
  obtain ⟨x, w, d, b, h⟩ := (k.extendPatch u.1).frontier_witness u.2
  refine ⟨x, d, Or.inr (mem_iUnion.mpr ⟨u.1, b⟩), fun v => ?_⟩
  obtain ⟨v, i⟩ := mem_iUnion.mp v
  rcases eq_or_ne u v with rfl|v'
  · exact h i
  exact disjoint_left.mp (k.disjoint_children u v v') w (RegionPair.remainder_subset i)

def nextStage : PartialIdentification f := {
  source := k.source
  target := k.target
  graph := k.graph
  Index := k.ChildIndex
  regions := k.child
  collapsedSets := k.collapsedSets
  valid i := (k.extendPatch _).child_valid i.2
  connected_target := k.connected_target
  exact_cover x p := k.cover_compl x p
  compatible i := {
    marking x y z m := (k.extends_patch i.1).maps ((k.extendPatch i.1).inner_marking i.2 x y z m)
    overlap_subset_side := k.overlap_subset_side i
    interior_disjoint := k.disjoint_interior_target i
    covers_gap := ((k.extendPatch i.1).covers_gap i.2).trans (subset_sUnion_of_mem
        (show k.plugImage i ∈ k.collapsedSets from Or.inr (mem_range_self _)))
    finite_heights := k.finite_heights i }
  disjoint_regions {_ _} h := k.disjoint_children _ _ h
  disjoint_balls {_ _} h := k.disjoint_balls _ _ h
  disjoint_collapsedSets := k.disjoint_collapsedSets
  finite_collapsedSets := p.finite_collapsedSets.union (finite_range _)
  compact := by rintro g (u|⟨z,rfl⟩); exact p.compact _ u; exact (k.extendPatch _).compact_plug z.2
  shrinkable := by rintro g (u|⟨z,rfl⟩); exact p.shrinkable _ u; exact (k.extendPatch _).shrinkable_plug z.2
  nontrivial:= by rintro g (u|⟨z,rfl⟩); exact p.nontrivial _ u; exact (k.extendPatch _).plug_nontrivial z.2
  witness := k.frontier_witness }

end

end OAI.Geometry.DiskEmbedding.Replication.StageExtension

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

namespace PartialIdentification
variable {f : FramedRegion→Prop} (p : PartialIdentification f)

abbrev remainder := ⋃ i, (p.regions i).remainder

abbrev openRegions := ⋃ i, interior (p.regions i).framedRegion.carrier

abbrev chartDomain (i : p.Index) := (p.regions i).embedding.solid ×ˢ (p.regions i).interval.full

def splits := ∀ i, (p.regions i).split ≠ none

structure Refines (p q : PartialIdentification f) (L : q.Index → p.Index) (ε : ℝ) : Prop where
  extends_graph : q.graph.Enlarges p.graph
  collapsedSets_mono : p.collapsedSets ⊆ q.collapsedSets
  has_gaps : q.splits
  nested_regions (v : q.Index) : (q.regions v).modelRegion ⊆ (p.regions (L v)).remainder
  nested_balls (v : q.Index) : (q.regions v).ball ⊆ interior (p.regions (L v)).framedRegion.carrier
  graph_subset : q.graph.graph ⊆ p.graph.graph ∪ ⋃ i, (p.regions i).modelRegion ×ˢ (p.regions i).framedRegion.carrier
  disjoint_source (u : q.Index) : Disjoint p.source (q.regions u).modelRegion
  target_diff_subset : q.target \ p.target ⊆ p.openRegions
  new_sets_subset (g : Set ModelSphere) : g ∈ q.collapsedSets \ p.collapsedSets → ∃ i, g ⊆ (p.regions i).remainder
  mesh (i) : SmallImage ε id (q.regions i).embedding.solid ∧ SmallImage ε id (q.regions i).ball
  height_contraction (i) : p.splits → (q.regions i).interval.len ≤ (3/4)*(p.regions (L i)).interval.len
  nested_domains (i : q.Index) : q.chartDomain i ⊆ p.chartDomain (L i)

end PartialIdentification

namespace BandIndex
variable {f : FramedRegion→Prop} {p : PartialIdentification f} (i : BandIndex p)

lemma length_bound (v : p.splits) : i.interval.len ≤ (3/4)* i.parent.interval.len := by
  obtain ⟨k, q⟩ := i; let p' := p.regions k
  obtain ⟨a, b⟩ : ∃ b : p'.interval.Gap, p'.split = some b := Option.ne_none_iff_exists'.1 (v k)
  have t : q.val ∈ Split.bands (some a) := b ▸ q.prop
  change q.val.len ≤ _
  rcases t with g|g
  · exact (show q.val = a.leftBand from g).symm ▸ a.left_bound.le
  exact (show q.val = a.rightBand from g).symm ▸ a.right_bound.le

end BandIndex

namespace StageExtension
variable {f : FramedRegion→Prop} {p : PartialIdentification f} {δ : p.Index→ℝ}
  (g : StageExtension p δ)

omit g in
private lemma comp_solid_subset (p d : TorusEmbedding) (t : d.solid ⊆ solidTorus) :
    (p.comp d).solid ⊆ p.solid := by
  unfold TorusEmbedding.solid TorusEmbedding.comp; rw [image_comp]; exact image_mono t

private lemma graph_cases (x) (h : x ∈ g.graph.graph) :
    x ∈ p.graph.graph ∨ ∃ i, (g.extendPatch i).patchGraph.rel x.1 x.2 :=
  h.elim Or.inl (fun b => Or.inr ((g.patchGraph_rel ..).1 b))

lemma refines (ε) (k : ∀ i, δ i ≤ ε) (v : ∀ i, ∀ x ∈ solidTorus, ∀ y ∈ solidTorus, dist x y < δ i→
    dist ((p.regions i).embedding.e x) ((p.regions i).embedding.e y) < ε) :
    p.Refines g.nextStage (fun (t : g.ChildIndex) => t.1.1) ε := by
  refine {
    extends_graph := g.enlarges
    has_gaps := fun i a => ?_
    collapsedSets_mono := subset_union_left
    nested_regions := fun i => (g.childRegion_subset i).trans (BandIndex.subset_remainder (i : g.ChildIndex).1)
    nested_balls := fun i => g.childBall_subset i
    target_diff_subset := ?_
    disjoint_source := fun i => (g.avoids_source i).symm
    new_sets_subset := ?_
    mesh := ?_
    nested_domains := ?_
    height_contraction := fun i t => (i : g.ChildIndex).1.length_bound t
    graph_subset := ?_ }
  · cases a
  · intro x v; obtain v|⟨z,t⟩ := g.graph_cases x v; exact Or.inl v
    let k := g.extendPatch z; exact Or.inr (mem_iUnion.mpr ⟨z.1, RegionPair.remainder_subset (z.subset_remainder (k.modelPatch_subset (k.patchGraph.mem_dom t))), k.data.subset_carrier (k.patchGraph.mem_ran t)⟩)
  · rintro x ⟨v, q⟩; obtain ⟨i, t⟩ := mem_iUnion.mp ((show x ∈ p.target ∨ _ from v).resolve_left q)

    apply mem_iUnion.mpr; refine ⟨i.1, ?_⟩; by_contra e
    obtain ⟨x, t', k, w, rfl⟩ := (g.extendPatch i).data.outer_contact ⟨t, e⟩
    exact q (p.graph.mem_ran ((p.compatible _).marking x t' k _))
  · intro b c; obtain ⟨u, rfl⟩ := (show b ∈ p.collapsedSets∪range g.plugImage from c.1).resolve_left c.2; exact ⟨u.1.1, (g.plug_subset u).trans u.1.subset_remainder⟩
  · intro i; change SmallImage ε _ (g.child i).embedding.solid ∧ SmallImage ε _ _
    let t : g.ChildIndex := i
    refine ⟨?_, fun x b y c => ((g.refinement t.1.1).small_balls t.1.2 t.2 x b y c).trans_le
        (k t.1.1)⟩
    rintro _ ⟨x, b, rfl⟩ _ ⟨y, c, rfl⟩
    let p := (g.extendPatch t.1).data
    have i : (p.tori.embedding t.2).e x ∈ (p.tori.embedding t.2).solid := mem_image_of_mem _ b
    have u : (p.tori.embedding t.2).e y ∈ (p.tori.embedding t.2).solid := mem_image_of_mem _ c
    exact v t.1.1 _ (interior_subset (p.tori.inside t.2 i)) _
      (interior_subset (p.tori.inside t.2 u)) ((g.refinement t.1.1).small_tori t.1.2 t.2 _ i _ u)
  · intro i; let t : g.ChildIndex := i
    exact prod_mono (comp_solid_subset _ _ ((g.extendPatch t.1).data.tori.inside t.2 |>.trans
          interior_subset))
      (t.1.interval_subset.trans t.1.parent.split.remainder_subset)

end StageExtension
namespace PartialIdentification
variable {f : FramedRegion → Prop} (H : AdmitsRefinement f) (p : PartialIdentification f)
include H
theorem exists_refinement (ε) (d : 0 < ε) :
    ∃ (q : PartialIdentification f) (L : q.Index→p.Index), p.Refines q L ε := by
  choose δ m v using fun i => Metric.uniformContinuousOn_iff.mp (compact_solidTorus.uniformContinuousOn_of_continuous
    (p.regions i).embedding.embeds.continuous.continuousOn) ε d
  let a i := min (δ i) ε
  let r : StageExtension p a :=
    ⟨fun i => Classical.choice (H _ (p.valid i) _ _ _ _ (lt_min (m i) d))⟩
  refine ⟨r.nextStage, _, r.refines _ (fun i => min_le_right ..) (fun i x t y h p => v i x t y h
        (p.trans_le (min_le_left ..)))⟩

end PartialIdentification
end

end OAI.Geometry.DiskEmbedding.Replication
