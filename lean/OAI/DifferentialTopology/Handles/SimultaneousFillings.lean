module

public import OAI.DifferentialTopology.Handles.AuxiliaryDisks
public import OAI.DifferentialTopology.Handles.MeridianDisks
public import OAI.DifferentialTopology.Handles.ExteriorLoops

/-! Simultaneous disk fillings disjoint from the other prescribed compact sets. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev circleMap := unitCircle → complexTwoSpace

variable {J : Type}

/--
Commutation relations implying trivial transport around the boundary circle in the exterior.
-/
def BoundaryTransportRelation (U : Set complexTwoSpace) (t : circleMap) (a : Finset circleMap) :
    Prop :=
 ∀ {G : Type}[Group G] (H : (timeParameter → complexTwoSpace) → G), IsPathTransport U H →
     (∀ x ∈ a,∀ y ∈ a, x 1 = y 1 → Commute (H (circlePath x)) (H (circlePath y))) → H (circlePath t) = 1

def availableOpenSet (O : Set complexTwoSpace) (K : J → Set complexTwoSpace) (j : J) :=
    O \ ⋃k ∈ {m|j ≠ m}, K k

structure RelativeFillingData (O : Set complexTwoSpace) (R : J → Set complexTwoSpace)
    (t : J → circleMap) (a : J → Finset circleMap) : Prop where
 openDomain : IsOpen O
 compactObstacles :∀ j, IsCompact (R j)
 dimensionBound :∀ j, CountablyParametrized 2 (R j)
 disjoint : Pairwise (Disjoint on R)
 paths :∀ j, ContinuousInto (t j) (O ∩ R j)
 auxiliaryPaths :∀ j,∀ x ∈ a j, ContinuousInto x (O ∩ R j)
 boundsDisks :∀ j,∀ x ∈ a j, TrivialBoundaryTransport (availableOpenSet O R j) x
 transportCondition :∀ j, BoundaryTransportRelation (O ∩ R j) (t j) (a j)

variable {O : Set complexTwoSpace} {R K : J → Set complexTwoSpace}
 {t : J → circleMap} {a : J → Finset circleMap} {j k : J}

lemma availableOpenSet_open [Finite J] (w : IsOpen O) (m :∀ k, IsCompact (K k)) : IsOpen
    (availableOpenSet O K j) :=
 w.sdiff ((toFinite _).isCompact_biUnion fun _ _ => m _).isClosed

lemma availableOpenSet_self (dis : Pairwise (Disjoint on K)) : O ∩ K j ⊆ availableOpenSet O K j :=
  fun x a => ⟨a.1, fun h => by obtain ⟨_, n, t⟩ := mem_iUnion₂.mp h; exact disjoint_left.mp (dis n) a.2 t⟩
lemma availableOpenSet_ne (n : j ≠ k) : Disjoint (availableOpenSet O K j) (K k) :=
 disjoint_left.mpr fun _ i r => i.2 (mem_iUnion₂.mpr ⟨k, n, r⟩)

/-- Construct a disk filling for the chosen index while avoiding the other prescribed compact sets. -/
theorem RelativeFillingData.exists_disjoint_fillings
  {I : Type}[Finite I][Finite J] {d : I → ambientSelfMap} {A : Set I}
  (h : RelativeFillingData O R t a)
  (m :∀ k, IsCompact (K k))
  (inc : R j ⊆ K j)
  (dis : Pairwise (Disjoint on K))
  (b : GenericDiskFamily d A O)
  (p : Disjoint (K j) (diskImages d A))
  (e : BoundaryOutside d A (availableOpenSet O K j))
  (c :∀ x ∈ a j, TrivialBoundaryTransport (availableOpenSet O K j) x) :
 ∃ g W, GenericDiskFamily g A O ∧ RelativeDiskPerturbation d g A (availableOpenSet O K j) ∧
    IsCompact W ∧ R j ⊆ W ∧ W ⊆ R j ∪ O ∧
    (∀ k : J, j ≠ k → Disjoint W (K k)) ∧ Disjoint W (diskImages g A) ∧ TrivialBoundaryTransport (W ∩ O) (t j) := by
 let V := availableOpenSet O K j
 let S := O ∩ R j

 have s : S ⊆ V ∩ R j := fun _ x => ⟨availableOpenSet_self dis ⟨x.1, inc x.2⟩, x.2⟩
 have dR : Disjoint (R j) (diskImages d A) := p.mono_left inc
 have l : S ⊆ diskExterior d A V := fun _ x => ⟨(s x).1, disjoint_left.mp dR x.2⟩
 obtain ⟨g, b',-, v, x⟩ := kill_exterior_loops (T := {circlePath (t j)}) (b.mono le_rfl sdiff_subset)
    e (availableOpenSet_open h.openDomain m) (h.compactObstacles _).isClosed dR (h.dimensionBound j) (finite_singleton _)
    (by rintro _ rfl; exact (h.paths j).continuousInto_circlePath.mono s)

    (fun H t b w q =>
      mem_singleton_iff.mp q ▸ h.transportCondition j H (t.restrict l) (fun _ px _ py z => b
        ((h.auxiliaryPaths _ _ px).mono l).continuousInto_circlePath
        ((h.auxiliaryPaths _ _ py).mono l).continuousInto_circlePath
        (by simp[circlePath]) (by simp[circlePath]) (by simp[circlePath, z])
        (c _ px).trivialTransport (c _ py).trivialTransport))
 have dg : Disjoint (R j) (diskImages g A) := v.preserves_disjoint (disjoint_sdiff_self_right) dR
 have a : S ⊆ diskExterior g A V := fun _ y => ⟨(s y).1, disjoint_left.mp dg y.2⟩
 obtain ⟨P, r, u, f⟩ := TrivialBoundaryTransport.exists_compact_support (V := diskExterior g A V)
   ⟨(h.paths j).mono a,
      fun _ t => x _ t _ (mem_singleton _)⟩
 refine ⟨g, R j ∪ P,?_,?_, (h.compactObstacles _).union r, subset_union_left,
     union_subset_union (subset_refl _) (fun _ n => (u n).1.1),
     fun k n =>?_, disjoint_union_left.mpr ⟨dg, disjoint_left.mpr (fun _ w => (u w).2)⟩,
     f.mono (fun _ w => ⟨Or.inr w, (u w).1.1⟩)⟩
 · exact (v.mono le_rfl sdiff_subset).extend_genericity b b'
 · exact v.mono le_rfl sdiff_subset
 exact disjoint_union_left.mpr
    ⟨(dis n).mono_left inc, disjoint_left.mpr fun _ w => disjoint_left.mp (availableOpenSet_ne n) (u w).1⟩

abbrev auxiliaryIndices (a : J → Finset circleMap) : Type := Σj : J,↥(a j)
abbrev allDiskIndices (I : Type) (a : J → Finset circleMap) : Type := I ⊕ auxiliaryIndices a

variable {I : Type}

def activeIndices (I : Type) (a : J → Finset circleMap) (L : Set J) : Set (allDiskIndices I a) :=
    {i|Sum.rec (motive:=fun _=>Prop) (fun _=>True) (fun u=>u.1∈L) i}

structure DisjointBoundaryData (O : Set complexTwoSpace) (R K : J → Set complexTwoSpace)
    (t : J → circleMap)
   (a : J → Finset circleMap) (d : allDiskIndices I a → ambientSelfMap) (L : Set J) : Prop where
 compact :∀ j, IsCompact (K j)
 disjoint : Pairwise (Disjoint on K)
 obstacles_subset :∀ j, R j ⊆ K j
 unchanged :∀ j ∉ L, K j ⊆ R j ∪ O ∧ TrivialBoundaryTransport (K j ∩ O) (t j)
 avoids :∀ j, Disjoint (K j) (diskImages d (activeIndices I a (L\{j})))
 genericDisks : GenericDiskFamily d (activeIndices I a L) O
 boundaryOutside : BoundaryOutside d (range Sum.inl) O
 fillings:∀j∈L,∀x:↥(a j),MapsTo (diskMap (d (.inr ⟨j,x⟩))) closedUnitDisk O ∧
         HomotopicOn x.val (restrictedFamily (diskMap (d (.inr ⟨j, x⟩)))) univ (O ∩ K j)
variable {L : Set J} {d : allDiskIndices I a → ambientSelfMap}

lemma activeIndices_mono {E : Set J} (h : E ⊆ L) : activeIndices I a E ⊆ activeIndices I a L := by
 rintro (_|_)
 · exact fun _ => trivial
 exact fun x => h x
lemma activeIndices_base : range
    (@Sum.inl I (auxiliaryIndices a)) ⊆ activeIndices I a L := by rintro _ ⟨u, rfl⟩; exact trivial

lemma DisjointBoundaryData.trivialBoundaryTransport (q:DisjointBoundaryData O R K t a d L)(h:j∈L):
 ∀ x ∈ a j, TrivialBoundaryTransport (availableOpenSet O K j) x := by
 intro x v
 let i : allDiskIndices I a :=.inr ⟨j, ⟨x, v⟩⟩
 have y : i ∈ activeIndices I a L := h
 obtain ⟨b, c'⟩ := q.fillings j h ⟨x, v⟩
 have c : HomotopicOn x (restrictedFamily (diskMap (d i))) univ (availableOpenSet O K j) :=
   c'.weaken le_rfl (availableOpenSet_self q.disjoint) le_rfl
 refine TrivialBoundaryTransport.of_homotopic c (TrivialBoundaryTransport.of_disk_restriction (fun z u => ⟨b u,?_⟩) (q.genericDisks.continuousOn_diskMap y))
 intro w
 obtain ⟨k, g, r⟩ := mem_iUnion₂.mp w
 exact disjoint_left.mp (q.avoids k) r ⟨(i, z), ⟨show i ∈ activeIndices I a _ from And.intro h g, u⟩, rfl⟩

lemma DisjointBoundaryData.boundaryOutside_remaining (q : DisjointBoundaryData O R K t a d L)
    (j : J) :
 BoundaryOutside d (activeIndices I a (L\{j})) (availableOpenSet O K j) := by
 rintro ⟨i, z⟩ ⟨v, r⟩ t
 cases i with
 | inl i => exact q.boundaryOutside _ ⟨mem_range_self _, r⟩ t.1
 | inr u =>
   change u.1∈L\{j} at v
   refine lt_of_le_of_ne (mem_closedUnitDisk_iff.mp r) ?_
   intro e
   let p : unitCircle := ⟨z, mem_sphere_zero_iff_norm.mpr e⟩
   exact disjoint_left.mp (availableOpenSet_ne (k := u.1) (n := Ne.symm v.2)) t
     (((q.fillings u.1 v.1 u.2).2.swap.maps (mem_univ p)).2)

lemma DisjointBoundaryData.remove_one_boundary [Finite I][Finite J]
  (h : RelativeFillingData O R t a)
  (q:DisjointBoundaryData O R K t a d L)(i:j∈L):
 ∃ K' g, DisjointBoundaryData O R K' t a g (L\{j}) ∧ RelativeDiskPerturbation d g (range Sum.inl) O := by
 classical
 let A := activeIndices I a (L\{j})
 obtain ⟨g, W, b, y, c, v, w, m, n, s⟩ := h.exists_disjoint_fillings q.compact (q.obstacles_subset j) q.disjoint
    (q.genericDisks.mono (activeIndices_mono sdiff_subset) le_rfl)
    (q.avoids j) (q.boundaryOutside_remaining j) (q.trivialBoundaryTransport i)
 let r := y.mono activeIndices_base sdiff_subset
 refine ⟨fun k => if k = j then W else K k, g,
    ⟨?_,?_,?_,?_,?_, b,?_,?_⟩, r⟩
 · intro k; split
   · exact c
   exact q.compact k
 · intro k l a'
   change Disjoint (if k = j then _ else _) (if l = j then _ else _)
   split
   · subst k; rw [ite_eq_right a'.symm]; exact m l a'
   rename_i e
   split
   · exact (m k (Ne.symm e)).symm
   exact q.disjoint a'
 · intro k; split
   · subst k; exact v
   exact q.obstacles_subset k
 · intro k t'; split
   · subst k; exact ⟨w, s⟩
   rename_i e
   exact q.unchanged _ (fun t'' => t' ⟨t'', e⟩)

 · intro k; split
   · exact n.mono_right (diskImages_mono _ (activeIndices_mono sdiff_subset))
   rename_i e
   exact (y.mono (activeIndices_mono sdiff_subset) le_rfl).preserves_disjoint (availableOpenSet_ne (Ne.symm e)).symm
     ((q.avoids k).mono_right (diskImages_mono _ (activeIndices_mono (E:=(L\{j})\{k}) (L:=L\{k}) fun _ t=>⟨t.1.1,t.2⟩)))
 · exact fun _ u d => q.boundaryOutside _ u ((r.mem_iff u).mp d)
 intro k u x
 have e : k ≠ j := u.2
 rw[ite_eq_right e]
 obtain ⟨t, j'⟩ := q.fillings _ u.1 x
 exact ⟨fun p z => ((y.mono le_rfl sdiff_subset).mem_iff
    (p := (Sum.inr ⟨k, x⟩, p)) ⟨u, z⟩).mpr (t z),
   j'.congrNear (fun _ _ => rfl)
   fun p _ => y.eq_off_support u (unitSphere.unit p)
      (disjoint_right.mp (availableOpenSet_ne (Ne.symm e)) (j'.swap.maps (mem_univ p)).2)⟩

lemma DisjointBoundaryData.remove_all_boundaries [Finite I][Finite J]
  (h : RelativeFillingData O R t a) (q : DisjointBoundaryData O R K t a d L) :
 ∃ K' g, DisjointBoundaryData O R K' t a g ∅ ∧ RelativeDiskPerturbation d g (range Sum.inl) O := by
 have f := toFinite L
 induction L, f using Set.Finite.induction_on generalizing K d with
 | empty => exact ⟨_, _, q,.refl ..⟩
 | @insert i l m _ u =>
    obtain ⟨_, _, n, v⟩ := q.remove_one_boundary h (mem_insert ..)
    rw [show insert i l\{i} = l by grind] at n
    obtain ⟨_, _, b, x⟩ := u n
    exact ⟨_, _, b, v.trans x⟩

end DifferentialTopology.Handles

end

end

end OAI
