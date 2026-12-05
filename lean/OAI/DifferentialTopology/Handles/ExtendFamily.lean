module

public import OAI.DifferentialTopology.Handles.TowerCollars
public import OAI.DifferentialTopology.Handles.SheetPaths

/-! Extending a family of towers by attaching new towers at their outgoing circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y K L V U : Set complexTwoSpace}
lemma HasInessentialNeighborhood.smaller {X : Type}[TopologicalSpace X] {U V K : Set X}
    (w : HasInessentialNeighborhood U K) (v : V ⊆ K) : HasInessentialNeighborhood U V := by
 obtain ⟨w, o, i, r⟩ := w; exact ⟨_, o, v.trans i, r⟩

/-- Every compact subset of X has a neighborhood inessential in V. -/
def HasInessentialNeighborhoods (V X : Set complexTwoSpace) :
    Prop :=∀ K, K ⊆ X → IsCompact K → HasInessentialNeighborhood V K

lemma HasInessentialNeighborhoods.sub (w : HasInessentialNeighborhoods V X) (y : Y ⊆ X) : HasInessentialNeighborhoods V Y := fun k j => w k (j.trans y)
lemma HasInessentialNeighborhood.hasInessentialNeighborhoods (w : HasInessentialNeighborhood V X) : HasInessentialNeighborhoods V X := fun _ v _ => w.smaller v

lemma proper_inter
   (p : IsOpen (V\X)) (k : IsCompact K) (u : K ⊆ V) :
    IsCompact (K ∩ X) := by
 convert k.diff p using 1; grind

lemma HasInessentialNeighborhoods.adjoin
    (p : IsOpen (V\X)) (v : X ⊆ V)
    (w : HasInessentialNeighborhoods V X) (k : IsCompact K) (a : HasInessentialNeighborhood V K)
    (i : IsPreconnected (X ∩ K)) :
   HasInessentialNeighborhoods V (X ∪ K) := by
 have t : K ⊆ V := by obtain ⟨_,-, l, r,-⟩ := a; exact l.trans r
 intro A m k'
 let P := (A ∪ K) ∩ X
 have h : IsCompact P := proper_inter p (k'.union k)
   (union_subset (m.trans (union_subset v t)) t)
 have e : P ∩ K = X ∩ K := by grind
 exact (HasInessentialNeighborhood.union h k (e.symm ▸ i) (w _ inter_subset_right h) a).smaller (by grind)

lemma HasInessentialNeighborhoods.union (p : IsOpen (V\X)) (v : X ⊆ V)
    (w : HasInessentialNeighborhoods V X)
   (q : IsOpen (V\Y)) (u : Y ⊆ V) (h : HasInessentialNeighborhoods V Y)
   (k : IsCompact (X ∩ Y)) (i : IsPreconnected (X ∩ Y)) :
   HasInessentialNeighborhoods V (X ∪ Y) := by
 intro A m k'
 let K := (A ∩ Y) ∪ (X ∩ Y)
 have l : IsCompact K := (proper_inter q k' (m.trans (union_subset v u))).union k
 have e : X ∩ K = X ∩ Y := by grind
 exact (w.adjoin p v l (h K (by grind) l) (e.symm ▸ i)) A (by grind) k'

lemma HasInessentialNeighborhoods.join
    {I : Type} {Y : I → Set complexTwoSpace}
    {S : Set I} (s : S.Finite)
    (p : IsOpen (V\X)) (v : X ⊆ V) (w : HasInessentialNeighborhoods V X)
    (k :∀ i ∈ S, IsCompact (Y i)) (l :∀ i ∈ S, Y i ⊆ V)
    (a :∀ i ∈ S, HasInessentialNeighborhood V (Y i))
    (d :∀ i ∈ S,∀ j ∈ S, i ≠ j → Y i ∩ Y j ⊆ X)
    (t :∀ i ∈ S, IsPreconnected (X ∩ Y i)) :
   HasInessentialNeighborhoods V (X ∪⋃i ∈ S, Y i) := by
 induction S, s using Finite.induction_on with
 | empty => simp; exact w

 | @insert i S n s ih =>
   have m := mem_insert i S
   have r := subset_insert i S
   have c j u := k j (r u)
   rw[biUnion_insert, union_left_comm, union_comm]
   refine HasInessentialNeighborhoods.adjoin ?_ (union_subset v (iUnion₂_subset fun j u => l j (r u)))
     (ih c (fun j u => l j (r u)) (fun j u => a j (r u)) (fun j u y z => d j (r u) y (r z))
        (fun j u => t j (r u))) (k i m) (a i m) ?_
   · rw[←sdiff_sdiff]
     exact p.sdiff (s.isCompact_biUnion c).isClosed
   convert t i m using 1
   apply Subset.antisymm _ (inter_subset_inter_left _ subset_union_left)
   rintro _ ⟨(u|j), b⟩
   · exact ⟨u, b⟩
   obtain ⟨j, u, z⟩ := mem_iUnion₂.mp j
   exact ⟨d _ m _ (r u) (fun v => n (v.symm ▸ u)) ⟨b, z⟩, b⟩

lemma HasInessentialNeighborhoods.trivialBoundaryTransport {f : unitCircle → complexTwoSpace}
    (a : HasInessentialNeighborhoods V X)
     (b : ContinuousInto f X) : TrivialBoundaryTransport V f :=
  (a _ (range_subset_iff.mpr b.mapsInto) (isCompact_range b.continuous)).trivial_boundary_transport
   ⟨b.continuous, fun _ => mem_range_self _⟩

variable {I : Type}

namespace TowerFamily
variable {G : TowerFamily I V}

structure CompatibleExtensions (G : TowerFamily I V) (a : G.Terminal → Tower) : Prop where
  disjoint : G.PairwiseDisjoint
  admissible :∀ i, (a i).Admissible
  compatible :∀ i, SameBoundaryGerm (a i).attachingBoundary.chart (G.terminalBoundary i).chart
  avoidsBase :∀ i, (a i).interiorSupport ⊆ V\G.support
  pairwiseDisjoint : Pairwise (fun i j => Disjoint (a i).interiorSupport (a j).interiorSupport)

def extensionAt (a : G.Terminal → Tower) (i : I) (j : (G i).tower.Terminal) := a ⟨i, j⟩

namespace CompatibleExtensions
variable {a : G.Terminal → Tower} (b : CompatibleExtensions G a) (i : I) {j l : G.Terminal}
include b

lemma interior_disjoint (j : G.Terminal) : Disjoint (a j).interiorSupport G.support :=
    disjoint_left.mpr fun _ m => (b.avoidsBase j m).2
lemma entry (j : G.Terminal) : (a j).attachingBoundary.support ⊆ G.support :=
    (b.compatible j).framedCircle_image_eq.symm ▸ G.outlet_subset j
lemma child_subset_ambient (j : G.Terminal) : (a j).support ⊆ V := by
 rw[(a j).support_eq_union]
 exact union_subset ((b.avoidsBase j).trans sdiff_subset) ((b.entry j).trans G.support_subset_ambient)

lemma pack : (G i).tower.DisjointExtensions (extensionAt a i) :=
 ⟨(G i).admissible, fun _ => b.admissible _, fun _ => b.compatible _, fun _ =>
    (b.interior_disjoint _).mono_right ((G i).image.trans (G.wall i)),
    fun j k d => b.pairwiseDisjoint fun e => d (by cases e; rfl)⟩

def extend : TowerFamily I V := fun i =>
  {collar := (G i).collar
   tower := (G i).tower.extend (extensionAt a i)
   admissible := (b.pack i).admissible_graft
   sameBoundary := ((b.pack i).compatible.entrance).trans (G i).sameBoundary
   occupiesExterior := by
     rw[(b.pack i).interiorSupport_extend]
     exact union_subset (G i).occupiesExterior (iUnion_subset fun j u m =>
        let h := b.avoidsBase ⟨i, j⟩ m
        ⟨h.1, fun q => h.2 (G.wall _ ((G i).collarAgreement q))⟩) }

lemma collaredTower : (b.extend i).support = (G i).support ∪ ⋃j : (G i).tower.Terminal,
    (a ⟨i, j⟩).interiorSupport := by
 change (G i).collar.support ∪ Tower.support (Tower.extend (G i).tower (extensionAt a i)) = _
 rw [(b.pack i).compatible.W_extend]; exact union_assoc .. |>.symm

lemma fits : b.extend.PairwiseDisjoint := by
 intro l j n
 rw[b.collaredTower, b.collaredTower, disjoint_union_left, disjoint_union_right]
 refine ⟨⟨b.disjoint n, disjoint_iUnion_right.mpr fun k => (b.interior_disjoint _).symm.mono_left (G.wall _)⟩,?_⟩
 apply disjoint_iUnion_left.mpr
 intro i
 rw[disjoint_union_right]
 exact ⟨(b.interior_disjoint _).mono_right (G.wall _),
  disjoint_iUnion_right.mpr fun k => b.pairwiseDisjoint (mt (congrArg fun m : G.Terminal => m.1) n)⟩

lemma wall_eq : b.extend.support = G.support ∪ ⋃j : G.Terminal, (a j).interiorSupport := by
 unfold TowerFamily.support
 rw [show (⋃j : G.Terminal, (a j).interiorSupport) =
    ⋃i : I,⋃l : (G i).tower.Terminal, (a ⟨i, l⟩).interiorSupport from iUnion_sigma (fun j : Σi : I, (G i).tower.Terminal => (a j).interiorSupport)]
 simp_rw[b.collaredTower]
 rw[iUnion_union_distrib]

lemma meet (n : j ≠ l) : (a j).support ∩ (a l).support ⊆ G.support := by
 rw[(a j).support_eq_union, (a l).support_eq_union]
 have := b.entry j; have := b.entry l
 grind [Set.disjoint_left.mp (b.pairwiseDisjoint n)]

lemma contact (j : G.Terminal) : G.support ∩ (a j).support = (a j).attachingBoundary.support := by
 rw [(a j).support_eq_union, inter_union_distrib_left, (b.interior_disjoint j).symm.inter_eq,
     empty_union, inter_eq_self_of_subset_right (b.entry _)]

lemma all : b.extend.support = G.support ∪⋃j : G.Terminal, (a j).support := by
 rw[b.wall_eq]
 apply Subset.antisymm (union_subset_union Subset.rfl (iUnion_mono fun _ => Tower.nostrict _))
 refine union_subset subset_union_left (iUnion_subset fun j =>?_)

 rw[(a j).support_eq_union]
 exact union_subset
   (fun _ m => Or.inr (mem_iUnion.mpr ⟨j, m⟩))
   ((b.entry _).trans subset_union_left)

lemma hasInessentialNeighborhoods [Finite I]
   (o : IsOpen V) (w : HasInessentialNeighborhoods V G.support)
   (h :∀ j, HasInessentialNeighborhood V (a j).support) :
   HasInessentialNeighborhoods V b.extend.support := by
 rw[b.all, ←biUnion_univ]
 exact w.join finite_univ (G.proper o) G.support_subset_ambient (fun _ _ => Tower.compact_support _)
   (fun _ _ => b.child_subset_ambient _) (fun _ _ => h _) (fun _ _ _ _ => b.meet)
   (fun _ _ => by rw[b.contact]; exact FramedCircle.isPreconnected_image _)

lemma grade {l k : List StageType}
   (g : (G i).tower.HasLevels l)
   (h :∀ j : G.Terminal, (a j).HasLevels k) :
   (b.extend i).tower.HasLevels (l++k) := Tower.depth_graft (a := extensionAt a i) g (fun j => h ⟨_, j⟩)

end CompatibleExtensions

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
