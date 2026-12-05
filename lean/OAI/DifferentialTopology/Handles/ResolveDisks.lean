module

public import OAI.DifferentialTopology.Handles.UniformRadius

/-! Replacing intersecting disks by disjoint towers using meridian supports. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace TowerFamily

variable {I : Type} {V Y : Set complexTwoSpace} {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}
         {g : CrossingResolution G d Y} {l : StageType} {r : ℝ} {T : G.Terminal → HandleSites}

namespace CrossingResolution

def availableRegion (g : CrossingResolution G d Y) (T : G.Terminal → HandleSites)
    (j : G.Terminal) : Set complexTwoSpace :=
  baseInteriors d T j ∪ (⋃b ∈ g.incidentCrossings j, g.regions b \ resolvedSupport d T)
lemma neighborhood_diff_subset (b : G.Crossing d) : g.regions b \ resolvedSupport d T ⊆ V\G.support :=
  sdiff_subset_sdiff ((g.inessentialRegions b).subset_ambient) subset_union_left
lemma subset_ambient (m : G.TerminalDisks d) (j : G.Terminal) : g.availableRegion T j ⊆ V\G.support :=
  union_subset (remainder_subset_complement m j) (iUnion₂_subset fun _ _ => g.neighborhood_diff_subset _)
lemma disjoint_remainder (j) (b : G.Crossing d) : Disjoint (g.regions b\resolvedSupport d T)
    (baseInteriors d T j) :=
   disjoint_left.mpr fun _ a z => a.2 <| remainder_subset _ z
lemma CompatibleSurfaces.pairwise_disjoint (e : g.CompatibleSurfaces l r T) (m : G.TerminalDisks d) :
    Pairwise (Disjoint on g.availableRegion T) := by
 intro j k n
 change Disjoint (g.availableRegion T j) (g.availableRegion T k)
 rw[availableRegion, availableRegion, disjoint_union_left, disjoint_union_right]
 refine ⟨⟨e.pairwise_disjoint_remainders m n, disjoint_iUnion₂_right.mpr fun _ _ => (g.disjoint_remainder _ _).symm⟩,
     disjoint_iUnion₂_left.mpr fun a i => disjoint_union_right.mpr
       ⟨g.disjoint_remainder _ _, disjoint_iUnion₂_right.mpr fun b h =>?_⟩⟩
 cases eq_or_ne a b
 · subst b
   exact (n ((show (g.charts a).firstParam.1 = j from i).symm.trans h)).elim
 exact (g.disjointRegions ‹_›).mono sdiff_subset sdiff_subset

namespace CompatibleSurfaces
lemma exists_disjoint_towers [Finite I]
    (e : g.CompatibleSurfaces l r T) (m : G.TerminalDisks d) (o : IsOpen V) :
    ∀ j : G.Terminal,∃ w : TowerStage l, SameBoundaryGerm w.surface.attachingBoundary.chart (G.terminalBoundary j).chart ∧
       w.interiorSupport ⊆ g.availableRegion T j ∧ HasInessentialNeighborhood V w.support := by
 choose z h f using fun b => e.transferSupport b _ resolvedSupport_sub
   (small_proper (proper m o) (g.regionsOpen b) (g.inessentialRegions b).subset_ambient)
   (e.outside_puncturedImages b)
 intro j

 -- ScaledDisk assignment on this disk
 have p : InjOn (g.aperture e.pos) (g.incidentCrossings j) := fun _ i _ v y => g.inj j i v (congrArg ScaledDisk.center y)
 obtain ⟨q, c⟩ :∃ q : ScaledDisk → TowerStage l,∀ b ∈ g.incidentCrossings j, q (g.aperture e.pos b) = z b := by
   classical
   let q (p : ScaledDisk) := if m : p ∈ g.aperture e.pos '' g.incidentCrossings j then z (Classical.choose m) else Classical.arbitrary _
   refine ⟨q, fun b i =>?_⟩
   have x := mem_image_of_mem i (f := g.aperture e.pos)
   obtain ⟨u, v⟩ := Classical.choose_spec x
   unfold q; rw[dite_eq_left x, p u i v]

 have y {p : ScaledDisk} (t : p ∈ (T j).sites) : p ∈ g.aperture e.pos '' g.incidentCrossings j := e.sites j ▸ t
 have a : TowerStage.FramedAttachments (T j) q (d j) := by
   refine ⟨e.embedded_puncturedDisk m j, (m.boundaryMatches j).left_nullFrameLoop,?_,?_,?_⟩
   · intro _ t
     obtain ⟨b, i, rfl⟩ := y t
     rw[c _ i,←(show _ = j from i)]
     exact (h b).symm
   · intro _ t
     obtain ⟨b, i, rfl⟩ := y t
     rw[c _ i]
     exact disjoint_right.mpr fun _ k u => (f _ k).2 (puncturedImage_subset _ u)
   intro u t v k n
   obtain ⟨b, i, rfl⟩ := y t
   obtain ⟨a, v, rfl⟩ := y k
   change Disjoint (q _).interiorSupport (q _).interiorSupport
   rw[c _ i, c _ v]
   exact (g.disjointRegions (mt (congrArg _) n)).mono
     ((f _).trans sdiff_subset) ((f _).trans sdiff_subset)
 obtain ⟨w, x, t, u⟩ := a.exists_assembled_stage
 have si : w.interiorSupport ⊆ g.availableRegion T j := by
    rw[t]
    refine union_subset subset_union_left (iUnion₂_subset fun z m =>?_ )
    obtain ⟨b, i, rfl⟩ := y m
    rw[c _ i]
    exact fun _ v => Or.inr (mem_iUnion₂.mpr ⟨_, i, f b v⟩)

 have same := x.trans (m.boundaryMatches j)
 refine ⟨_, same, si, w.inessentialNeighborhood o ?_ ?_⟩
 · rw[w.support_eq_union, same.framedCircle_image_eq]
   exact union_subset ((si.trans (g.subset_ambient m j)).trans sdiff_subset)
       ((G.outlet_subset j).trans G.support_subset_ambient)
 intro v
 obtain ⟨p, t, z⟩ := u v.1
 obtain ⟨b, i, rfl⟩ := y t
 rw[c _ i] at z
 have r : range (w.outletCircle v).circle ⊆ g.regions b := by
   rw[←FramedCircle.image_eq_range_circle]
   exact (z.trans (f b)).trans sdiff_subset
 exact (g.inessentialRegions b).trivial_boundary_transport ⟨(w.outletCircle v).continuous_circle, fun _ => r (mem_range_self _)⟩
end CompatibleSurfaces

end CrossingResolution
end TowerFamily
lemma MeridianSupport.transfer_of_inter_subset {V W K L : Set complexTwoSpace} {x : complexTwoSpace}
  (t : MeridianSupport V W x K)
  (a:∀ᶠy in 𝓝 x, y∈L ↔ y∈W)
  (c : IsOpen (V\W)) (i : IsOpen (V\L))
  (e : K ∩ L ⊆ W) :
    MeridianSupport V L x K := by
 apply t.transfer
 intro y m
 by_cases h : y ∈ W
 · have h := mem_singleton_iff.mp (t.intersectionSubset ⟨m, h⟩)
   exact h.symm ▸ a
 filter_upwards[c.mem_nhds ⟨t.inessentialNeighborhood.subset_ambient m, h⟩,
   i.mem_nhds ⟨t.inessentialNeighborhood.subset_ambient m, fun k => h (e ⟨m, k⟩)⟩]
   using fun _ j k => iff_of_false k.2 j.2

lemma LiftsMeridians.trans {U V A}
    (d : LiftsMeridians U V) (e : LiftsMeridians V A) : LiftsMeridians U A :=
 ⟨d.subset.trans e.subset, fun _ i r => d.transport _ i (e.transport _ (i.mono d.subset) r)⟩

namespace TowerFamily.CrossingResolution
variable {I : Type} {V Y : Set complexTwoSpace} {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}
         {g : CrossingResolution G d Y} {l : StageType} {r : ℝ} {T : G.Terminal → HandleSites}

variable {H : TowerFamily I V}
lemma subset_enlarged_support (i : G.Terminal) :
    g.availableRegion T i ⊆ G.cappedSupport d ∪⋃b, g.regions b :=
  union_subset ((remainder_subset i).trans (resolvedSupport_sub.trans subset_union_left))
   (iUnion₂_subset fun j _ => fun _ z => Or.inr (mem_iUnion.mpr ⟨j, z.1⟩))

lemma strong_of_inessential [Finite I]
   (m : G.TerminalDisks d) (k : H.PairwiseDisjoint)
   (q :∀ i, (H i).collar.interiorSupport = (G i).collar.interiorSupport)
   (o : IsOpen V) (u : IsOpen (V\Y))
   (l : H.support ⊆ G.cappedSupport d ∪⋃b, g.regions b)
   (y : Disjoint (G.cappedSupport d) Y) (d : LiftsMeridians (V\Y) V) (w : HasInessentialNeighborhoods V H.support) :
   H.ExteriorCondition Y := by
 have v : Disjoint H.support Y := (disjoint_union_left.mpr ⟨y, disjoint_iUnion_left.mpr g.avoidsObstacles⟩).mono_left l
 refine ⟨k, u, v, w, LiftsMeridians.trans (k.propagates.pulls u (small_proper (H.proper o) u sdiff_subset)
    (subset_sdiff.mpr ⟨H.support_subset_ambient, v⟩) ?_) d⟩

 intro i
 obtain ⟨x, t, K, h, e, f⟩ := g.retained i
 rw[q i]
 refine ⟨x, MeridianSupport.trivialMeridian (V := V) ?_ u (subset_sdiff.mpr ⟨h.inessentialNeighborhood.subset_ambient, f⟩), t⟩
 have b := k.propagates.area i
 rw[q i] at b
 refine h.transfer_of_inter_subset ?_ (m.proper o) (H.proper o) ?_
 · exact ((b _ t).and (m.propagates.area i _ t)).mono fun _ p => p.1.trans p.2.symm

 rintro z ⟨a, j⟩
 exact (l j).resolve_right (disjoint_left.mp (disjoint_iUnion_right.mpr e) a)

end TowerFamily.CrossingResolution
namespace TowerFamily

/--
Resolve intersections of terminal disks by inserting towers. At a self-intersection only one
preimage needs to be punctured.
-/
theorem TerminalDisks.exists_resolved_family {I : Type}[Finite I] {V} {G : TowerFamily I V}
    {d : G.Terminal → ambientSelfMap}
    (m : G.TerminalDisks d)
    (old : HasInessentialNeighborhoods V G.support)
    {S : Set (Set complexTwoSpace)}
    (h : SupportConditions V (G.cappedSupport d) S)
    (p : HasFiniteDisjointSupports V (G.cappedSupport d) S (regularLocus (G.cappedSupport d)))
    (a :∀ Y ∈ S, LiftsMeridians (V\Y) V)
    (l : StageType) :
    ∃ Y ∈ S,∃ z : G.Terminal → Tower,∃ b : G.CompatibleExtensions z, (∀ j, (z j).HasLevels [l]) ∧ b.extend.ExteriorCondition Y := by
 obtain ⟨Y, v, ⟨g⟩⟩ := m.exists_meridian_family h p
 obtain ⟨r, T, e⟩ := g.exists_disjoint_cuts m l
 choose t w f d1 using e.exists_disjoint_towers m h.ambientOpen
 let z j := Tower.singleStage (t j)
 have i j : (z j).interiorSupport ⊆ g.availableRegion T j := (Tower.singleStage_interiorSupport (t j)).symm ▸ f j
 have b : G.CompatibleExtensions z := ⟨m.disjoint, fun _ => Tower.singleStage_ok _, w,
     fun j => (i _).trans (g.subset_ambient m j),
     fun _ _ n => (e.pairwise_disjoint m n).mono (i _) (i _)⟩

 refine ⟨Y, v, z, b, fun _ => Tower.singleStage_hasLevels _,
    g.strong_of_inessential m b.fits (fun _ => rfl) h.ambientOpen (h.complementsOpen _ v) ?_ (h.disjoint _ v) (a _ v)
     (b.hasInessentialNeighborhoods h.ambientOpen old (fun j => (Tower.singleStage_W (t j)).symm ▸ d1 j))⟩
 rw[b.wall_eq]
 exact union_subset (subset_union_left.trans subset_union_left)
    (iUnion_subset fun _ => (i _).trans (g.subset_enlarged_support _))

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
