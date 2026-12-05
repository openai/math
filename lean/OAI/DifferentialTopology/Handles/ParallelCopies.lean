module

public import OAI.DifferentialTopology.Handles.ShiftAttachments

/-! Disjoint meridian supports obtained from parallel copies of a collared tower. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {V W T U : Set complexTwoSpace}
structure MeridianNeighborhood (V W : Set complexTwoSpace) (x : complexTwoSpace)
    (L : Set complexTwoSpace)
   (p : Bool → circleMap) : Prop where
   compact : IsCompact L
   inessentialNeighborhood : HasInessentialNeighborhood V L
   supportsMeridian :∀ K, L ⊆ K → IsCompact K → HasInessentialNeighborhood V K → Disjoint (K\L) W →
            (∀ u, TrivialBoundaryTransport (K\W) (p u)) → MeridianSupport V W x K

namespace CollaredTower
variable {t : CollaredTower V} {d : t.TerminalFamily} {J : Type}

open scoped Function
def translatedSupport (t : CollaredTower V) (T : Set complexTwoSpace) (h : ambientSelfMap) :
    Set complexTwoSpace := h '' (t.tower.attachingCircles ∪ T)

/-- Disjoint supports for the meridians in a chart of the paired collars. -/
structure DisjointSupports (t : CollaredTower V) (W T : Set complexTwoSpace) (P : circleMap)
   (h : J×Bool → ambientSelfMap)
   (x : J → complexTwoSpace) (L : J → Set complexTwoSpace) : Prop where
   neighborhoods : ∀ j, MeridianNeighborhood V W (x j) (L j) (fun u => h (j, u) ∘ P)
   disjoint : Pairwise (Disjoint on L)
   allowedOverlaps : ∀ j u, L j ∩ h (j, u) '' T = range (h (j, u) ∘ P)
   avoidsOthers : ∀ j k, j ≠ k →∀ u, Disjoint (L j) (h (k, u) '' T)

def BoundaryHomotopy (t : CollaredTower V) (T : Set complexTwoSpace) (P : circleMap) :=
    HomotopicOn P t.collar.boundary.circle univ T

variable {P : circleMap} {h : J×Bool → ambientSelfMap} {x : J → complexTwoSpace} {L : J → Set complexTwoSpace}
namespace DisjointSupports
variable {Y : Set complexTwoSpace} {K : J×Bool → Set complexTwoSpace}

lemma surgeryPresentation (s : t.DisjointSupports W T P h x L)
   {O : Set complexTwoSpace}
   (u : t.BoundaryHomotopy T P)
   (cs :∀ i, Continuous (h i))
   (dn :∀ j, Disjoint (L j) O)
   (dv :∀ j i, Disjoint (L j) (h i '' t.tower.attachingCircles))
   (b :∀ i, t.translatedSupport T (h i) ⊆ K i)
   (l :∀ i, K i ⊆ t.translatedSupport T (h i) ∪ O)
   (y :∀ i, Disjoint W (K i))
   {S : Set (Set complexTwoSpace)} (m : Y ∈ S)
   (a : Pairwise (Disjoint on K))
   (f :∀ i, IsCompact (K i)) (w :∀ i, HasInessentialNeighborhood V (K i))
   (ld :∀ j, Disjoint (L j) Y) (kd :∀ j, Disjoint (K j) Y)
   (p :∀ i, TrivialBoundaryTransport (K i) (t.movedBoundary (h i))) :
  Injective x ∧ HasDisjointSupports V W S (range x) := by
 have tr (i) : h i '' T ⊆ K i := (image_mono subset_union_right).trans (b i)
 have qu (i) : HomotopicOn (h i ∘ P) (t.movedBoundary (h i)) univ (K i) :=
      HomotopicOn.join u (cs i).continuousOn (image_subset_iff.mp (tr i))
 have lk (j i) : L j ∩ K i = L j ∩ h i '' T := by
   refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (tr i))
   rintro z ⟨m, k⟩
   have e := l i k
   rw[translatedSupport, image_union] at e
   rcases e with (q|q)|q
   · exact (disjoint_left.mp (dv j i) m q).elim
   · exact ⟨m, q⟩
   exact (disjoint_left.mp (dn _) m q).elim

 set R := fun j => L j ∪⋃u, K (j, u)
 apply TowerFamily.exists_injective_supported (K := R) _ _ m (fun j => disjoint_union_left.mpr
   ⟨ld j, disjoint_iUnion_left.mpr fun i => kd _⟩)
 · intro j
   have li : L j ⊆ R j := subset_union_left
   have ki u : K (j, u) ⊆ R j := (subset_iUnion (fun v => K (j, v)) u).trans subset_union_right
   refine (s.neighborhoods j).supportsMeridian _ li
       ((s.neighborhoods j).compact.union (isCompact_iUnion fun _ => f _))
       ?_ ?_ (fun u => (TrivialBoundaryTransport.of_homotopic (qu _) (p (j, u))).mono
         (subset_sdiff.mpr ⟨ki _, (y _).symm⟩))
   · dsimp only [R]
     rw[←biUnion_univ]
     refine HasInessentialNeighborhood.iUnion (s.neighborhoods j).compact finite_univ (fun i _ => f _)
       (fun i _ => by rw[lk, s.allowedOverlaps]; exact isPreconnected_range (continuousOn_univ.mp (qu _).cont))
       (fun i _ v _ n z r => False.elim (disjoint_left.mp
          (a (show (j, i) ≠ (j, v) from mt (congrArg Prod.snd) n)) r.1 r.2))
       (s.neighborhoods j).inessentialNeighborhood (fun _ _ => w _)
   refine (disjoint_iUnion_left.mpr (fun (u : Bool) => (y (j, u)).symm)).mono_left ?_
   dsimp only[R]; grind
 have m :∀ j k, j ≠ k → Disjoint (L j) (⋃u, K (k, u)) := by
   intro j k n
   refine disjoint_iUnion_right.mpr fun u => disjoint_iff_inter_eq_empty.mpr ?_
   rw[lk, (s.avoidsOthers _ _ n _).inter_eq]
 intro j k n
 exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨s.disjoint n, m _ _ n⟩,
    disjoint_union_right.mpr ⟨(m _ _ n.symm).symm, disjoint_iUnion_left.mpr fun i =>
       disjoint_iUnion_right.mpr fun v => a (show (j, i) ≠ (k, v) from mt (congrArg Prod.fst) n)⟩⟩

lemma _root_.OAI.DifferentialTopology.Handles.RelativeDiskPerturbation.second_diskImages
   {I : Type} {d g : I → ambientSelfMap} {A : Set I}
   (a : RelativeDiskPerturbation d g A U) : diskImages g A ⊆ diskImages d A ∪ U := by
  rintro _ ⟨p, m, rfl⟩
  by_cases e : evaluateDiskFamily g p ∈ U
  · exact Or.inr e
  exact Or.inl ⟨p, m, (a.movesInside _ m e).eval_eq⟩

lemma _root_.OAI.DifferentialTopology.Handles.RelativeDiskPerturbation.support_subset_union
   {I : Type} {G : TowerFamily I V} {d g : G.Terminal → ambientSelfMap}
   (a : RelativeDiskPerturbation d g univ U) : G.cappedSupport g ⊆ G.cappedSupport d ∪ U := by
  unfold TowerFamily.cappedSupport; rw [union_assoc G.support]
  exact union_subset_union Subset.rfl a.second_diskImages

/-- The finite-stage pairing mechanism. -/
lemma exists_injective_supports [Finite J] (s : t.DisjointSupports W T P h x L)
   (p : t.BoundaryHomotopy T P) (k : IsCompact T) (r : CountablyParametrized 2 T)
   (m : t.AdmissibleCaps d)
   (z : Disjoint W (t.singletonFamily.cappedSupport d))
   {N : Set complexTwoSpace}
   (i : t.cappedSupport d ⊆ N)
   (u : IsOpen N) (v : N ⊆ V\W) (q : InessentialIn V N)
   (c :∀ j x, SmoothAt (h j) x)
   (plate :∀ j, t.translatedSupport T (h j) ⊆ N \ t.singletonFamily.cappedSupport d)
   (spear :∀ j, h j '' t.cappedCircles d ⊆ N \ t.support)
   (o : Pairwise (fun i j => Disjoint (t.translatedSupport T (h i)) (t.translatedSupport T (h j))))
   (off : Pairwise (fun i j => Disjoint (h i '' t.cappedCircles d) (t.translatedSupport T (h j))))
   (dv :∀ j i, Disjoint (L j) (h i '' t.cappedCircles d))
   (ld :∀ j, Disjoint (L j) (t.singletonFamily.cappedSupport d)) :
   Injective x ∧ HasDisjointSupports V W (admissibleObstacles t W) (range x) := by
 set O := (N\t.support) \ ⋃j, L j
 have no : IsOpen (N\t.support) := small_proper t.proper u (v.trans sdiff_subset)
 have g (i) : Continuous (h i) := continuous_iff_continuousAt.mpr fun x => (c i x).continuousAt
 have ov : O ⊆ V\t.support := sdiff_subset.trans (sdiff_subset_sdiff_left (v.trans sdiff_subset))
 obtain ⟨h', K, a, b, n, j⟩ := m.exists_relative_perturbation g
   (no.sdiff (isCompact_iUnion fun j => (s.neighborhoods j).compact).isClosed)
   ov (R := fun j => t.translatedSupport T (h j))
   (fun _ => (t.tower.compact_sheets.union k).image (g _))
   (fun i => (t.tower.parametrizable_sheets.union r).image _ (fun _ _ => c i _))
   (fun _ => image_mono subset_union_left)
   (fun i => subset_sdiff.mpr ⟨spear i, disjoint_iUnion_right.mpr fun j => (dv _ _).symm⟩)
   o off
   (fun i => (subset_sdiff.mp (plate i)).2.mono_right subset_union_right)
 have L0 i : Disjoint (L i) O := disjoint_sdiff_self_right.mono_left (subset_iUnion _ _)
 have ON : O ⊆ N := sdiff_subset.trans sdiff_subset
 have wn : Disjoint W N := (subset_sdiff.mp v).2.symm
 have nv := v.trans sdiff_subset
 have y : t.AdmissibleCaps h' := ⟨a, m.uncappedRoot, _, u, by
    exact union_subset (support_subset_cappedSupport.trans i)
       (b.second_diskImages.trans (union_subset (subset_union_right.trans i) ON)), nv, q⟩
 have member : t.singletonFamily.cappedSupport h' ∈ admissibleObstacles t W := ⟨h', y, rfl, (disjoint_union_right.mpr
    ⟨z, wn.mono_right ON⟩).mono_right b.support_subset_union⟩
 have ks i : K i ⊆ N := (j i).2.1.trans (union_subset ((plate i).trans sdiff_subset) ON)
 refine s.surgeryPresentation p g L0 (fun i l => (dv i l).mono_right (image_mono subset_union_left))
    (fun i => (j i).1) (fun i => (j i).2.1) (fun _ => wn.mono_right (ks _))
    member n (fun i => (j i).2.2.2.1)
    (fun _ => ⟨_, u, ks _, nv, q⟩)
    (fun i => (disjoint_union_right.mpr ⟨ld _, L0 i⟩).mono_right b.support_subset_union)
    (fun i => disjoint_union_right.mpr ⟨?_, (j i).2.2.1⟩) (fun i => (j i).2.2.2.2)
 exact (disjoint_union_left.mpr
     ⟨(subset_sdiff.mp (plate i)).2.mono_right subset_union_left,
     (subset_sdiff.mp ov).2.mono_right t.singletonFamily_w.le⟩).mono_left (j i).2.1

end DisjointSupports
end CollaredTower
end DifferentialTopology.Handles

end

end

end OAI
