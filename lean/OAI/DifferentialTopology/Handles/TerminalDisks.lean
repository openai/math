module

public import OAI.DifferentialTopology.Handles.SeparateTowers
public import OAI.DifferentialTopology.Handles.AccessibleNeighborhoods

namespace OAI

@[expose] public section

/-! Systems having generic terminal disks. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma framedDisk_edges {J : Type} {d : J → ambientSelfMap} {V : Set complexTwoSpace}
    (a :∀ i, Disjoint (d i '' attachingCircle) V) : BoundaryOutside d univ V := fun p x h =>
  lt_of_le_of_ne (mem_closedUnitDisk_iff.mp x.2) fun e => disjoint_right.mp (a p.1) h ⟨_, boundary_subset_attachingCircle (mem_unitCircleSet.mpr e), rfl⟩

lemma PreservesBoundaryCollars.fin {J : Type}[Finite J] {d : J → ambientSelfMap}
    {V : Set complexTwoSpace} {r : ℝ}
    (i : PreservesBoundaryCollars d r V) (v : r<1)
    (p :∀ j, FramedDisk (d j) V)
    (a : GenericDiskFamily d univ V) :
   (doublePointLocus d univ ∩ V).Finite := by
 let A :=⋃j, diskMap (d j) '' closedDisk r
 have y : closedDisk r ⊆ closedUnitDisk := fun _ m => mem_closedUnitDisk_iff.mpr ((closedDisk_mem.mp m).trans v.le)
 have k : IsCompact A := isCompact_iUnion fun j => (isCompact_closedDisk r).image_of_continuousOn
    ((a.continuousOn_diskMap (mem_univ j)).mono y)
 have e : A ⊆ V := iUnion_subset fun j => image_subset_iff.mpr fun _ m => (p j).image _
      ((closedDisk_mem.mp m).trans_lt v)
 refine (a.doublePointLocus_fin (disjoint_left.mpr fun _ m n => m.2 <| e n) k.isClosed).subset ?_
 rintro x ⟨m, h⟩
 refine ⟨m,?_⟩
 by_contra n
 have l :∀ p ∈ diskParameters (univ : Set J), evaluateDiskFamily d p = x → p ∈ boundaryParameters J r := by
    intro p j v

    refine ⟨trivial, (lt_of_not_ge (show ¬‖p.2‖ ≤ r from ?_)).le, mem_closedUnitDisk_iff.mp j.2⟩
    exact fun z => n (mem_iUnion.mpr ⟨p.1, p.2, closedDisk_mem.mpr z, v⟩)
 obtain ⟨p, t, q, u, w, d, c⟩ := m
 exact w (i _ (l _ t d) _ (l _ u c) (d ▸ h) (d.trans c.symm))

variable {I : Type} {V U Y : Set complexTwoSpace}

namespace TowerFamily
variable {G : TowerFamily I V}

/--
Terminal caps agree with the prescribed attaching germs. Their interiors may intersect
transversely.
-/
structure TerminalDisks (G : TowerFamily I V) (d : G.Terminal → ambientSelfMap) : Prop where
 disjoint : G.PairwiseDisjoint
 genericDisks : GenericDiskFamily d univ (V\G.support)
 boundaryMatches :∀ j, SameBoundaryGerm (d j) (G.terminalBoundary j).chart
 framed :∀ j, FramedDisk (d j) (V\G.support)

def cappedSupport (G : TowerFamily I V) (d : G.Terminal → ambientSelfMap) :
    Set complexTwoSpace := G.support ∪ diskImages d univ
def crossingLocus (G : TowerFamily I V) (d : G.Terminal → ambientSelfMap) :
    Set complexTwoSpace := doublePointLocus d univ ∩ (V\G.support)

namespace TerminalDisks
variable {d h : G.Terminal → ambientSelfMap} (b : G.TerminalDisks d)
include b

lemma edges : BoundaryOutside d univ (V\G.support) := framedDisk_edges fun j =>
  (b.boundaryMatches j).image_attachingCircle_eq.symm ▸ disjoint_left.mpr fun _ x y => y.2 <| G.outlet_subset _ x

lemma fin [Finite I] : (G.crossingLocus d).Finite := by
 obtain ⟨_, y, w⟩ := ((intact_eventually (V := V\G.support) b.boundaryMatches b.disjoint.face
   (fun i => disjoint_left.mpr fun _ m n => n.2 <| G.outlet_subset _ m)).filter_mono
    (nhdsWithin_le_nhds (s := Iio 1)) |>.and self_mem_nhdsWithin).exists
 exact y.fin w b.framed b.genericDisks

lemma iff {p : G.Terminal× ℂ} (m : p ∈ diskParameters univ) :
   evaluateDiskFamily d p ∈ V\G.support ↔ ‖p.2‖<1 := ⟨b.edges _ m, (b.framed p.1).image p.2⟩
lemma rim {j : G.Terminal} {x : ℂ} (h :‖x‖= 1) : diskMap (d j) x ∈ (G.terminalBoundary j).support :=
   (((b.boundaryMatches j).eqOn_attachingCircle (boundary_subset_attachingCircle (mem_unitCircleSet.mpr h))).symm ▸
    mem_image_of_mem _ (boundary_subset_attachingCircle (mem_unitCircleSet.mpr h)) : d j (x, 0) ∈ _)
lemma sub : diskImages d univ ⊆ V := by
   rintro _ ⟨p, x, rfl⟩
   rcases (mem_closedUnitDisk_iff.mp x.2).eq_or_lt with h|h
   · exact G.support_subset_ambient (G.outlet_subset _ (b.rim h))
   exact ((b.iff x).mpr h).1
lemma support_subset_ambient : G.cappedSupport d ⊆ V := union_subset G.support_subset_ambient b.sub

lemma compact_support [Finite I] : IsCompact (diskImages d univ) :=
    b.genericDisks.isCompact_diskImages
lemma proper [Finite I] (o : IsOpen V) : IsOpen (V\G.cappedSupport d) := by
 rw [cappedSupport,←sdiff_sdiff]; exact (G.proper o).sdiff (b.compact_support.isClosed)

lemma update
    (t : RelativeDiskPerturbation d h univ U)
    (u : U ⊆ V\G.support)
    (q : GenericDiskFamily h univ U) :
   G.TerminalDisks h := by
 have s (j : G.Terminal) : SameBoundaryGerm (h j) (d j) := by
   refine eventually_nhdsSet_iff_forall.mpr ?_
   rintro _ ⟨x, rfl⟩
   have e : diskParameters univ (j, x.val) := ⟨trivial, circle_mem_closedDisk x⟩
   exact t.fixedOutside _ e
      (mt (fun w => (b.iff e).mp (u w)) (by simp))
 refine ⟨b.disjoint, t.extend_genericity b.genericDisks q, fun j => (s j).trans (b.boundaryMatches j),?_⟩
 intro j
 constructor
 · rintro ⟨z, _⟩ ⟨m, rfl⟩
   exact q.localDiffeoAt (j, z) ⟨trivial, m⟩
 intro x m
 have e : diskParameters univ (j, x) := ⟨trivial, mem_closedUnitDisk_iff.mpr m.le⟩
 by_cases l : evaluateDiskFamily h (j, x) ∈ U
 · exact u l
 change evaluateDiskFamily h (j, x) ∈ V\G.support
 rw[←(t.movesInside _ e l).eval_eq]; exact (b.iff e).mpr m

lemma trivialBoundaryTransport (j : G.Terminal) : TrivialBoundaryTransport (diskImages d univ)
    (G.terminalBoundary j).circle := by
 rw[FramedCircle.circle,←(b.boundaryMatches j).circleParam_eq]
 exact show TrivialBoundaryTransport _ (restrictedFamily (diskMap (d j))) from TrivialBoundaryTransport.of_disk_restriction
    (fun x m => ⟨(j, x), ⟨trivial, m⟩, rfl⟩) (b.genericDisks.continuousOn_diskMap (mem_univ _))

lemma inlet_trivialBoundaryTransport (i : I) : TrivialBoundaryTransport (G.cappedSupport d)
    (G i).collar.boundary.circle := by
 rw[←(G i).sameBoundary.circle_eq]
 exact (G i).admissible.trivialBoundaryTransport (((G i).tower.attachingCircles_in.trans (G i).image).trans
    ((G.wall i).trans subset_union_left))
    (fun j => (b.trivialBoundaryTransport ⟨i, j⟩).mono subset_union_right)
end TerminalDisks

variable {d : G.Terminal → ambientSelfMap}

/-- Caps on all outgoing circles avoiding the tower family in a prescribed open set. -/
lemma PairwiseDisjoint.complete [Finite I]
    (a : G.PairwiseDisjoint)
    (u : U ⊆ V\G.support) (o : IsOpen U)
    (p :∀ i,∃ f, SameBoundaryGerm f (G.terminalBoundary i).chart ∧ FramedDisk f U) :
   ∃ d, G.TerminalDisks d ∧ (∀ p ∈ diskParameters univ, ‖p.2‖<1 → evaluateDiskFamily d p ∈ U) := by
 choose g y f using p
 have n := intact_eventually (V := U) y a.face (fun i =>
     disjoint_left.mpr fun _ m t => (u t).2 (G.outlet_subset _ m))

 obtain ⟨_, ⟨i, w⟩, e⟩ :=
   (((eventually_gt_nhds (zero_lt_one' ℝ)).and n).filter_mono
        (nhdsWithin_le_nhds (s := Iio 1)) |>.and self_mem_nhdsWithin).exists
 obtain ⟨d, j, s, m⟩ := w.perturb i e o f
 have h k : SameBoundaryGerm (d k) (G.terminalBoundary k).chart := (s k).trans (y k)
 have q :∀ p ∈ diskParameters univ,‖p.2‖<1 → evaluateDiskFamily d p ∈ U := fun p _ => (m p.1).image _
 have r : BoundaryOutside d univ (V\G.support) := framedDisk_edges fun i =>
    (h i).image_attachingCircle_eq.symm ▸ disjoint_left.mpr fun _ x y => y.2 <| G.outlet_subset _ x
 refine ⟨d, ⟨a, ⟨j.localDiffeoAt, fun {_ _} x y z v => j.doublePoints x y z (q _ x (r _ x v))⟩, h, fun i =>
    ⟨(m i).localDiffeoAt, fun _ t => u <| (m i).image _ t⟩⟩, q⟩

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
