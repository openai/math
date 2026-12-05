module

public import OAI.DifferentialTopology.Handles.TowerPropagation

namespace OAI

@[expose] public section

/-! Regular locus propagation on terminal disks. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma fin_lift {X Y : Type}[TopologicalSpace X]
   {f : X → Y} {K : Set X} {S : Set Y}
   (k : IsCompact K) (s : S.Finite)
   (v :∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
   (K ∩ f ⁻¹' S).Finite := by
 classical
 choose! U i d using v
 obtain ⟨t, p, q⟩ := k.elim_nhds_subcover _ i
 have h := t.finite_toSet.biUnion (t := fun x => U x ∩ f ⁻¹' S) (fun x y =>
    (s.subset <| image_subset_iff.mpr fun x (h : x ∈ U _ ∩ f ⁻¹' S) => h.2).of_finite_image
        ((d _ (p _ y)).mono inter_subset_left))
 refine h.subset ?_
 rintro z ⟨m, n⟩
 obtain ⟨x, j, w⟩ := mem_iUnion₂.mp (q m)
 exact mem_iUnion₂.mpr ⟨x, j, w, n⟩

variable {f : ambientSelfMap} {U W M B : Set complexTwoSpace}

lemma framedDisk_propagationPiece
    {g : FramedCircle}
    (s : SameBoundaryGerm f g.chart)
    (p : FramedDisk f U)
    (d : Disjoint U g.support)
    (y :∀ x ∈ closedUnitDisk,∀ z ∈ closedUnitDisk, diskMap f x = diskMap f z → x = z ∨ diskMap f x ∈ B)
    (e : Disjoint g.support B)
    (b : B.Finite) :
     PropagationPiece g (f '' zeroSlice closedUnitDisk) B := by
   let M := f '' zeroSlice closedUnitDisk
   have i : (zeroSlice closedUnitDisk).Pairwise (fun x z => f x = f z → f x ∈ B) := by
     rintro ⟨x, k⟩ ⟨m, rfl : k = 0⟩ ⟨z, t⟩ ⟨r, rfl : t = 0⟩ n o
     exact (y _ m _ r o).resolve_left (mt (fun a => Prod.ext a rfl) n)
   have c : ContinuousOn f (zeroSlice closedUnitDisk) := fun x h => (p.localDiffeoAt _ h).smoothAt.continuousAt.continuousWithinAt
   have l : attachingCircle ⊆ zeroSlice closedUnitDisk := by
     rintro _ ⟨x, rfl⟩; exact ⟨circle_mem_closedDisk _, rfl⟩
   have r : f '' attachingCircle = g.support := s.image_attachingCircle_eq
   have a : g.support ⊆ M := r ▸ (image_mono (f := f) l : f '' attachingCircle ⊆ M)
   have o (x)(m:x∈zeroSlice closedUnitDisk)(n:f x∉B): ∀ᶠz in 𝓝 x, f z∈M ↔ z∈zeroSlice closedUnitDisk:=
      EmbeddingOn.eventually_mem_image_iff (isCompact_zeroSlice isCompact_closedUnitDisk) m c (p.localDiffeoAt x m).toImmersionAt
         fun z t h => not_not.mp (fun j => n (i m t (Ne.symm j) h.symm))
   refine ⟨(isCompact_zeroSlice isCompact_closedUnitDisk).image_of_continuousOn c, a, Or.inr ⟨fun x m =>?_,?_⟩⟩
   · filter_upwards[s.compactOpenNhds m, o x (l m) (disjoint_left.mp e (r ▸ mem_image_of_mem _ m))] with y d t
     exact d ▸ t
   intro W P t u v
   have s1 (z) (m : z ∈ closedUnitDisk) : ImmersionAt (diskMap f) z := (immersionAt_column z).join (p.localDiffeoAt (z, 0) ⟨m, rfl⟩).toImmersionAt
   have q : ball (0 : ℂ) 1 ⊆ closedUnitDisk := fun _ h => mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp h).le
   let D := ball (0 : ℂ) 1 \ (closedUnitDisk ∩ diskMap f ⁻¹' B)
   have pre : IsPreconnected (diskMap f '' D) := (CountablyParametrized.isPathConnected_complement
       (fin_lift isCompact_closedUnitDisk b (fun z m => (s1 z m).inj)).countable.countablyParametrized (t := 0) localDim_complex
       (by decide) isOpen_ball ((convex_ball _ _).isConnected
         ⟨_, mem_ball_self one_pos⟩)).isConnected.isPreconnected.image _ (fun _ m =>
            (s1 _ (q m.1)).smoothAt.continuousAt.continuousWithinAt)
   let T := M\(g.support ∪ B)
   have sub : T ⊆ diskMap f '' D := by
     rintro _ ⟨⟨⟨x, z⟩, ⟨m, rfl : z = 0⟩, rfl⟩, n⟩
     refine ⟨x, ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedUnitDisk_iff.mp m) ?_),
        fun j => n (Or.inr j.2)⟩, rfl⟩
     exact fun h => n (Or.inl (r ▸ mem_image_of_mem _ (boundary_subset_attachingCircle (mem_unitCircleSet.mpr h))))
   have back : diskMap f '' D ⊆ T := by
     rintro _ ⟨x, m, rfl⟩
     exact ⟨⟨(x, 0), ⟨q m.1, rfl⟩, rfl⟩, not_or.mpr ⟨disjoint_left.mp d
       (p.image x (mem_ball_zero_iff.mp m.1)), fun i => m.2 ⟨q m.1, i⟩⟩⟩
   have reg : T ⊆ regularLocus W := by
     intro z j
     refine RegularSheetPoint.congrNear (?_ : RegularSheetPoint M z) (t _ j)
     obtain ⟨x, m, rfl⟩ := sub j
     refine ⟨f, (x, 0), rfl, p.localDiffeoAt _ ⟨q m.1, rfl⟩, rfl,?_⟩
     filter_upwards[o (x, 0) ⟨q m.1, rfl⟩ (fun n => j.2 (Or.inr n)),
         continuousAt_fst.eventually (isOpen_ball.eventually_mem m.1)] with w h i
     exact h.trans (and_iff_right (q i))
   have h := u.propagate_connected (sub.antisymm back ▸ pre) reg (v.nonempty_inter_of_local_inclusion (by
      intro x m
      have w:∀ᶠy in 𝓝 x,y∉B:= b.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp e m)
      filter_upwards [w] with y h l
      exact ⟨l.1, not_or.mpr ⟨l.2, h⟩⟩))
   exact (g.parametrizedDimension.union b.countable.countablyParametrized).subset
      (fun x m => not_not.mp fun n => m.2 (h ⟨m.1, n⟩))

namespace TowerFamily
variable {I : Type} {V : Set complexTwoSpace} {G : TowerFamily I V}

/-- Cover by collared towers with optional terminal pieces. -/
structure PropagationData (G : TowerFamily I V) (N : Set complexTwoSpace)
    (K : I → Set complexTwoSpace) (B : Set complexTwoSpace) : Prop where
  disjoint : G.PairwiseDisjoint
  union_eq : N =⋃i, (G i).collar.support ∪ K i
  pieces :∀ i, PropagationPiece (G i).collar.boundary (K i) B
  contained :∀ i, K i ⊆ V
  avoids :∀ i, Disjoint (G i).collar.support B
  overlapsCollar :∀ i j, (G i).collar.support ∩ K j ⊆ {x|i = j ∧ x ∈ (G i).collar.boundary.support}
  pairwiseOverlap : Pairwise (fun i j => K i ∩ K j ⊆ B)

lemma PairwiseDisjoint.propagationCover (a : G.PairwiseDisjoint) :
    PropagationData G G.support (fun i => (G i).tower.support) ∅ := by
 refine ⟨a, rfl, fun i => PropagationPiece.congrNear ((G i).admissible.propagationPiece (disjoint_empty _)) (G i).sameBoundary.symm,
    fun i => (G i).image.trans (G i).support_subset_ambient, fun _ => (disjoint_empty _),?_,?_⟩
 · intro i j x w
   have e : i = j := not_not.mp fun h => disjoint_left.mp (a h) ((G i).collarAgreement w.1) ((G j).image w.2)
   subst j; exact ⟨rfl, (G i).union_at ▸ w⟩
 intro i j n x h; exact (disjoint_left.mp (a n) ((G i).image h.1) ((G j).image h.2)).elim

variable {d : G.Terminal → ambientSelfMap}

def cappedMember (d : G.Terminal → ambientSelfMap) (i : I) : Set complexTwoSpace :=
    (G i).tower.extendedSupport (fun j => d ⟨i, j⟩ '' zeroSlice closedUnitDisk)

namespace TerminalDisks
variable (m : G.TerminalDisks d)
include m

lemma disk_inter_subset_circle (j : G.Terminal) :
   G.support ∩ d j '' zeroSlice closedUnitDisk ⊆ (G.terminalBoundary j).support := by
 rintro _ ⟨s, ⟨x, k⟩, ⟨p, rfl : k = 0⟩, rfl⟩
 exact m.rim <| le_antisymm (mem_closedUnitDisk_iff.mp p)
    (not_lt.mp fun h => ((m.framed j).image _ h).2 s)

lemma diskUnion_inter_subset (i : I) :
    G.support ∩ cappedMember d i ⊆ (G i).tower.support := by
  rintro x ⟨p, (y|u)⟩
  · exact y
  obtain ⟨j, k⟩ := mem_iUnion.mp u
  exact (G i).tower.outlet_subset _ (m.disk_inter_subset_circle ⟨i, j⟩ ⟨p, k⟩)

lemma inner_spots {j k : G.Terminal} {y : complexTwoSpace} (r : y ∉ G.support)
    {x z : ℂ} (p : x ∈ closedUnitDisk) (q : z ∈ closedUnitDisk)
    (l : (j, x) ≠ (k, z))
    (e : diskMap (d j) x = y)
    (f : diskMap (d k) z = y) : y ∈ G.crossingLocus d :=
    ⟨⟨_, ⟨trivial, p⟩, _, ⟨trivial, q⟩, l, e, f⟩, m.sub ⟨(j, x), ⟨trivial, p⟩, e⟩, r⟩

lemma mem_attachingCircle {j : G.Terminal} {x : ℂ} (r : diskMap (d j) x ∈ G.support)
    (p : x ∈ closedUnitDisk) : (x, 0) ∈ attachingCircle :=
    boundary_subset_attachingCircle (mem_unitCircleSet.mpr <| le_antisymm (mem_closedUnitDisk_iff.mp p)
      (not_lt.mp fun h => ((m.framed j).image _ h).2 r))

lemma propagationPiece [Finite I] (j : G.Terminal) :
   PropagationPiece (G.terminalBoundary j) (d j '' zeroSlice closedUnitDisk) (G.crossingLocus d) := by
 refine framedDisk_propagationPiece (m.boundaryMatches j) (m.framed j)
   (disjoint_left.mpr fun _ x n => x.2 <| G.outlet_subset _ n) ?_
   (disjoint_left.mpr fun _ x n => n.2.2 <| G.outlet_subset _ x) m.fin
 intro x p z q e
 by_cases r : diskMap (d j) x ∈ G.support
 · have a := m.mem_attachingCircle r p
   have b := m.mem_attachingCircle (e ▸ r) q
   left
   exact congr_arg Prod.fst ((G.terminalBoundary j).diffeoOn.injOn a b
      (((m.boundaryMatches j).eqOn_attachingCircle a).symm.trans <| e.trans ((m.boundaryMatches j).eqOn_attachingCircle b)))

 by_cases h : x = z
 · exact Or.inl h
 exact Or.inr (m.inner_spots r p q (mt (congr_arg Prod.snd) h) rfl e.symm)

lemma local_union_eq :
    Pairwise (fun j k : G.Terminal => (d j '' zeroSlice closedUnitDisk) ∩ (d k '' zeroSlice closedUnitDisk) ⊆ G.support ∪ G.crossingLocus d) := by
  intro j k n y
  by_cases r : y ∈ G.support
  · intro; left; exact r
  rintro ⟨⟨⟨x, v⟩, ⟨p, rfl : v = 0⟩, e⟩, ⟨⟨z, v⟩, ⟨q, rfl : v = 0⟩, f⟩⟩
  exact Or.inr (m.inner_spots r p q (mt (congr_arg Prod.fst) n) e f)

lemma compatible_disks [Finite I] (i : I) :
    Tower.CompatibleSubsets (G i).tower (fun j => d ⟨i, j⟩ '' zeroSlice closedUnitDisk) (G.crossingLocus d) := by
   refine ⟨fun j => m.propagationPiece ⟨i, j⟩, fun j =>
        (inter_subset_inter_left _ ((G i).image.trans (G.wall i))).trans
           (m.disk_inter_subset_circle ⟨i, j⟩),?_⟩
   intro j k n y h
   exact (m.local_union_eq (fun e => n (by cases e; rfl)) h).imp
      (fun w => (G i).tower.outlet_subset j (m.disk_inter_subset_circle ⟨i, j⟩ ⟨w, h.1⟩)) id

omit m in lemma support_eq_iUnion : G.cappedSupport d =⋃i, (G i).collar.support ∪ cappedMember d i := by
 have h : diskImages d univ =⋃i,⋃j : (G i).tower.Terminal, d ⟨i, j⟩ '' zeroSlice closedUnitDisk := by
   ext x
   constructor
   · rintro ⟨⟨⟨i, j⟩, t⟩, m, rfl⟩
     exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, (t, 0), ⟨m.2, rfl⟩, rfl⟩⟩
   intro w
   obtain ⟨i, w⟩ := mem_iUnion.mp w
   obtain ⟨j, ⟨t, z⟩, ⟨p, rfl : z = 0⟩, rfl⟩ := mem_iUnion.mp w
   exact ⟨(⟨i, j⟩, t), ⟨trivial, p⟩, rfl⟩
 rw [cappedSupport, h]
 simp_rw[cappedMember, Tower.extendedSupport,←union_assoc]
 rw[iUnion_union_distrib]; rfl

lemma propagationCover [Finite I] :
   PropagationData G (G.cappedSupport d) (cappedMember d) (G.crossingLocus d) := by
 refine ⟨m.disjoint, support_eq_iUnion, fun i => ((m.compatible_disks i).propagationPiece (G i).admissible
      (disjoint_left.mpr fun _ x n => n.2.2 (G.wall i <| (G i).image x))).congrNear (G i).sameBoundary.symm,
   fun i => ?_, fun i => disjoint_left.mpr fun _ x n => n.2.2 (G.wall _ <| (G i).collarAgreement x),?_,?_⟩
 · exact fun _ y => m.support_subset_ambient (support_eq_iUnion ▸ (mem_iUnion.mpr ⟨i, Or.inr y⟩))
 · intro i j x h
   have u := (G i).collarAgreement h.1
   have q := m.diskUnion_inter_subset _ ⟨G.wall _ u, h.2⟩
   have e : i = j := not_not.mp fun n => disjoint_left.mp (m.disjoint n) u ((G j).image q)
   subst j; exact ⟨rfl, (G i).union_at ▸ ⟨h.1, q⟩⟩
 intro i j n x h
 have u : x ∉ G.support := fun r => disjoint_left.mp (m.disjoint n) ((G i).image (m.diskUnion_inter_subset _ ⟨r, h.1⟩))
     ((G j).image (m.diskUnion_inter_subset _ ⟨r, h.2⟩))
 obtain ⟨l, q⟩ := mem_iUnion.mp (Or.resolve_left h.1 (fun r => u (G.wall i <| (G i).image r)))
 obtain ⟨p, w⟩ := mem_iUnion.mp (Or.resolve_left h.2 (fun r => u (G.wall j <| (G j).image r)))
 exact (m.local_union_eq (mt (congr_arg Sigma.fst) n) ⟨q, w⟩).resolve_left u

end TerminalDisks

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
