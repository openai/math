module

public import OAI.DifferentialTopology.Handles.SurfaceGluing

/-! Agreement of the maps on the overlaps of an assembled surface. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace TowerStage
variable {m : StageType}
abbrev insertedSites (q : ScaledDisk → TowerStage m) (p : ScaledDisk) : HandleSites :=
    (q p).surface.sites
abbrev assembledSites (T : HandleSites) (q : ScaledDisk → TowerStage m) :=
    T.assemble (insertedSites q)
abbrev BaseFraming (T : HandleSites) (q : ScaledDisk → TowerStage m) :=
    (assembledSites T q).ambientSurface × ℂ → complexTwoSpace

structure FramedAttachments (T : HandleSites) (q : ScaledDisk → TowerStage m)
    (f : ambientSelfMap) : Prop where
    chart : DiffeoOn f (zeroSlice T.puncturedDisk)
    frameLoop : HasNullFrameLoop f
    boundaryMatches : ∀ p ∈ T.sites, SameBoundaryGerm (f ∘ p.extendNormal) (q p).surface.attachingBoundary.chart
    avoidsBase : ∀ p ∈ T.sites, Disjoint (f '' zeroSlice T.puncturedDisk) (q p).interiorSupport
    disjoint : T.sites.PairwiseDisjoint (fun p => (q p).interiorSupport)
namespace FramedAttachments
variable {T : HandleSites} {q : ScaledDisk → TowerStage m} {p : ScaledDisk} {f : ambientSelfMap}
   {w : BaseFraming T q}

def MatchesBase (f : ambientSelfMap) (w : BaseFraming T q) : Prop :=
    MatchesGerms (assembledSites T q).thickenedBase (zeroSlice T.puncturedDisk) f w

def MatchesInsertion (w : BaseFraming T q) (p : ScaledDisk) : Prop :=
    MatchesGerms (T.thickenedInclusion (insertedSites q) p) (q p).surface.sites.zeroSection (q p).surface.chart w

/-- The attaching chart agrees as a germ with the one on the inserted surface. -/
lemma attaching_germ_of_insertion (u : MatchesInsertion w p) (i : p ∈ T.sites) :
   SameBoundaryGerm (w ∘ (assembledSites T q).thickenedBase ∘ p.extendNormal) (q p).surface.attachingBoundary.chart := by
 apply eventually_nhdsSet_iff_forall.mpr
 intro x k
 have h := (u _ ((q p).surface.sites.thickenedBase_mapsTo_zeroSection k)).comp_tendsto
   (((q p).surface.sites.diffeoOn_thickenedBase_attachingCircle.localDiffeoAt x k).smoothAt.continuousAt)
 have t := T.thickenedInclusion_agrees_on_base (insertedSites q) i ((zeroSlice_mono ((q p).surface.sites).unitCircle_subset_puncturedDisk)
   (zeroSlice_unitCircleSet.symm ▸ k))
 exact (t.symm.fun_comp w).trans h

/-- Agreement of the exterior chart along the same attaching circle. -/
lemma attaching_germ_of_base (b : FramedAttachments T q f) (u : MatchesBase f w) (i : p ∈ T.sites) :
   SameBoundaryGerm (w ∘ (assembledSites T q).thickenedBase ∘ p.extendNormal) (q p).surface.attachingBoundary.chart := by
 apply SameBoundaryGerm.trans _ (b.boundaryMatches p i)
 apply eventually_nhdsSet_iff_forall.mpr
 intro x k
 exact (u _ (ScaledDisk.mapsTo_puncturedDisk_slice i k)).comp_tendsto
   (((p.diffeoOn_extendNormal attachingCircle).localDiffeoAt x k).smoothAt.continuousAt)

lemma eventuallyEq_on_inserted_region
  {g : BaseFraming T q}
  (b : FramedAttachments T q f) (u : MatchesBase f w) (i : p ∈ T.sites)
  (v : MatchesInsertion g p)
  {y} (h : y ∈ T.baseRegion (insertedSites q)) (d : y ∈ T.handleRegion (insertedSites q) p) :
   w =ᶠ[𝓝 y]g:=by
 obtain ⟨x, k, rfl⟩ := T.exists_attachingCircle_preimage _ i h d

 exact (((p.diffeoOn_extendNormal attachingCircle).localDiffeoAt x k).join ((T.diffeoOn_assembledBase (insertedSites q)).localDiffeoAt _
    (ScaledDisk.mapsTo_puncturedDisk_slice i k))).eventuallyEq_of_comp_localDiffeoAt (((b.attaching_germ_of_base u i).trans (attaching_germ_of_insertion v i).symm).compactOpenNhds k)

lemma exists_matching_frame_on
   (b : FramedAttachments T q f) {J : Set ScaledDisk} (k : J.Finite) (d : J ⊆ T.sites) :
    ∃ w : BaseFraming T q, MatchesBase f w ∧ ∀ p ∈ J, MatchesInsertion w p := by
 let a := insertedSites q
 induction J, k using Finite.induction_on with
 | empty =>
   obtain ⟨w, u⟩ := MatchesGerms.exists_matching_germs (T.diffeoOn_assembledBase a)
           (T.isCompact_puncturedDisk.prod (isCompact_singleton (x := (0 : ℂ)))) f
   exact ⟨w, u, fun _ i => i.elim⟩
 | @insert p J x fin ih =>
   have r : p ∈ T.sites := d (mem_insert ..)
   have l : J ⊆ T.sites := (subset_insert p _).trans d
   obtain ⟨w, u, t⟩ := ih l
   let A := T.baseRegion a ∪ ⋃q ∈ J, T.handleRegion a q
   have K : IsCompact A := (T.isCompact_baseRegion a).union
    (fin.isCompact_biUnion (fun _ j => T.isCompact_handleRegion a (l j)))
   obtain ⟨g, v⟩ := MatchesGerms.exists_matching_germs (T.thickenedInclusion_diffeoOn a r) (a p).isCompact_zeroSection (q p).surface.chart
   have h {y}(i:y∈A)(j:y∈T.handleRegion a p): w=ᶠ[𝓝 y]g:=by
     rcases i with e|e
     · exact b.eventuallyEq_on_inserted_region u r v e j
     obtain ⟨m, z, c⟩ := mem_iUnion₂.mp e
     exact (disjoint_left.mp (T.handleRegion_permute a r (l z) (fun e => x (e.symm ▸ z))) j c).elim
   obtain ⟨s, e₁, e₂⟩ := glue_germs K (T.isCompact_handleRegion a r) (fun _ y => h y.1 y.2)

   refine ⟨s, MatchesGerms.of_eventuallyEq u (T.diffeoOn_assembledBase a)
      (e₁.filter_mono (nhdsSet_mono subset_union_left)), ?_⟩
   intro y i
   rcases i with e|z
   · subst y; exact v.of_eventuallyEq (T.thickenedInclusion_diffeoOn a r) e₂
   refine MatchesGerms.of_eventuallyEq (t _ z) (T.thickenedInclusion_diffeoOn a (l z)) ?_
   exact e₁.filter_mono (nhdsSet_mono
     (fun _ h => Or.inr (mem_iUnion₂.mpr ⟨_, z, h⟩)))

structure CompatibleCharts (T : HandleSites) (q : ScaledDisk → TowerStage m)
    (f : ambientSelfMap) (w : BaseFraming T q) : Prop where
   agreesOnBase : MatchesBase f w
   agreesOnInsertions :∀ p ∈ T.sites, MatchesInsertion w p

lemma exists_compatibleCharts (b : FramedAttachments T q f) : ∃ w, CompatibleCharts T q f w :=
   let ⟨w, a, h⟩ := b.exists_matching_frame_on T.finite Subset.rfl; ⟨w, a, h⟩

namespace CompatibleCharts
lemma diffeoOn
    (c : CompatibleCharts T q f w) (b : FramedAttachments T q f) :
   DiffeoOn w (assembledSites T q).zeroSection := by
 rw [T.assemble_zeroSection _]
 apply diffeoOn_clusters
    (MatchesGerms.diffeoOn c.agreesOnBase (T.diffeoOn_assembledBase _) b.chart)
    (fun p i => MatchesGerms.diffeoOn (c.agreesOnInsertions p i) (T.thickenedInclusion_diffeoOn _ i) (q p).surface.diffeoOn)
    _ b.disjoint (by rw[MatchesGerms.image_eq c.agreesOnBase]; exact b.avoidsBase)
 intro p i y j
 obtain ⟨⟨z, h, rfl⟩, e⟩ := j
 have v := c.agreesOnInsertions p i
 left
 have k := show w (T.thickenedInclusion (insertedSites q) p z) = _ from (v _ h).eq_of_nhds
 rw[k]
 constructor
 · rw[(q p).surface.image_eq]; exact mem_image_of_mem _ h
 rintro ⟨x, d, t⟩
 have g := T.thickenedInclusion_agrees_on_base (insertedSites q) i ((zeroSlice_mono ((q p).surface.sites).unitCircle_subset_puncturedDisk)
    (zeroSlice_unitCircleSet.symm ▸ d))
 rw [←(q p).surface.diffeoOn.injOn ((q p).surface.sites.thickenedBase_mapsTo_zeroSection d) h t] at e
 exact e ⟨_, ScaledDisk.mapsTo_puncturedDisk_slice i d, g.eq_of_nhds.symm⟩

lemma attaching_germ_eq (c : CompatibleCharts T q f w) :
    SameBoundaryGerm (w ∘ (assembledSites T q).thickenedBase) f := by
 apply eventually_nhdsSet_iff_forall.mpr
 intro x d
 exact c.agreesOnBase x ((zeroSlice_mono T.unitCircle_subset_puncturedDisk) (zeroSlice_unitCircleSet.symm ▸ d))

lemma outgoing_germ_eq (c : CompatibleCharts T q f w) (i : p ∈ T.sites) (h : (q p).surface.Outlet) :
    SameBoundaryGerm (( (q p).surface.outgoingBoundary h).chart)
      (w ∘ (assembledSites T q).outletChart (p.compose h.1.val) h.2 ((q p).surface.outletRotation h)) := by
 apply eventually_nhdsSet_iff_forall.mpr
 let C := (q p).surface.sites
 intro x d
 have n := C.outletChart_diffeoOn h.2 h.1.prop ((q p).surface.smoothTwists _ h.1.prop h.2)
 have e := (c.agreesOnInsertions _ i _ (C.outletChart_maps h.2 (a := (q p).surface.outletRotation h) h.1.prop d)).comp_tendsto
    ((n.localDiffeoAt x d).smoothAt.continuousAt)
 have k := C.inclusion_outletChart (T.compatible_assembledSites (insertedSites q) i) h.1.prop h.2 ((q p).surface.smoothTwists _ h.1.prop h.2)
 exact e.symm.trans ((k.fun_comp w).filter_mono (nhds_le_nhdsSet d))

lemma _root_.OAI.DifferentialTopology.Handles.TowerStage.FramedAttachments.attachingBoundary_subset_base (b : FramedAttachments T q f) (i : p ∈ T.sites) :
   (q p).surface.attachingBoundary.support ⊆ f '' zeroSlice T.puncturedDisk := by
 rw[FramedCircle.support, ←(b.boundaryMatches _ i).image_attachingCircle_eq, image_comp]
 exact image_mono (image_subset_iff.mpr (ScaledDisk.mapsTo_puncturedDisk_slice i))

lemma image (c : CompatibleCharts T q f w) (b : FramedAttachments T q f) :
  w '' (assembledSites T q).zeroSection = f '' zeroSlice T.puncturedDisk ∪ ⋃p ∈ T.sites, (q p).surface.interiorImage := by
 rw [T.assemble_zeroSection _, image_union, HandleSites.baseRegion, MatchesGerms.image_eq c.agreesOnBase]
 apply Subset.antisymm
 · apply union_subset subset_union_left
   simp only [image_iUnion]
   refine iUnion₂_subset fun p i =>?_
   rw [HandleSites.handleRegion, MatchesGerms.image_eq (c.agreesOnInsertions _ i),←(q p).surface.image_eq, (q p).surface.image_eq_interior_union_boundary]
   exact union_subset (fun _ h => Or.inr <| mem_iUnion₂.mpr ⟨_, i, h⟩)
      ((b.attachingBoundary_subset_base i).trans subset_union_left)
 apply union_subset subset_union_left
 simp only [image_iUnion]
 refine subset_union_of_subset_right (iUnion₂_mono fun p i =>?_) _
 rw[HandleSites.handleRegion, MatchesGerms.image_eq (c.agreesOnInsertions _ i),←(q p).surface.image_eq]
 exact sdiff_subset

lemma interior_eq_union
 (c : CompatibleCharts T q f w) (b : FramedAttachments T q f) :
  w '' (assembledSites T q).zeroSection \ f '' attachingCircle = f '' zeroSlice (T.puncturedDisk\unitCircleSet) ∪ ⋃p ∈ T.sites, (q p).surface.interiorImage := by
 have h : attachingCircle ⊆ zeroSlice T.puncturedDisk := zeroSlice_unitCircleSet ▸ zeroSlice_mono T.unitCircle_subset_puncturedDisk
 have r : zeroSlice T.puncturedDisk \ attachingCircle = zeroSlice (T.puncturedDisk\unitCircleSet) := by
   rw [←zeroSlice_unitCircleSet]; ext; simp [zeroSlice]; tauto
 have d : Disjoint (⋃p ∈ T.sites, (q p).surface.interiorImage) (f '' attachingCircle) := by
   apply disjoint_left.mpr; intro z i
   obtain ⟨p, j, u⟩ := mem_iUnion₂.mp i
   exact fun s => disjoint_left.mp (b.avoidsBase p j) (image_mono h s) (Or.inl u)
 rw [c.image b, union_sdiff_distrib,←b.chart.injOn.image_sdiff_subset h, r, sdiff_eq_left.mpr d]

end CompatibleCharts

end FramedAttachments

end TowerStage

end DifferentialTopology.Handles

end

end

end OAI
