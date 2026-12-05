module

public import OAI.DifferentialTopology.Handles.SimultaneousFillings

/-! Thickening a compact filling to allow auxiliary disks. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {J : Type} [Finite J]

lemma exists_disjoint_compact_neighborhoods
  {X : Type*} [TopologicalSpace X][T2Space X][LocallyCompactSpace X][NormalSpace X]
  (R : J → Set X) (c :∀ j, IsCompact (R j)) (p : Pairwise (Disjoint on R))
  {M : J → Set X} (u :∀ j, M j ∈ 𝓝ˢ (R j)) :
 ∃ K : J → Set X, Pairwise (Disjoint on K) ∧∀ j, K j ∈ 𝓝ˢ (R j) ∧ IsCompact (K j) ∧ K j ⊆ M j := by
 have e : (univ : Set J).PairwiseDisjoint fun j => 𝓝ˢ (R j) :=
    fun i _ j _ n => disjoint_nhdsSet_nhdsSet
       (c i).isClosed (c j).isClosed (p n)
 obtain ⟨t, a, b⟩ := e.exists_mem_filter finite_univ
 choose K q r using fun i =>
   (c i).nhdsSet_basis_isCompact_isClosed.mem_iff.mp (inter_mem (u i) (a i))
 exact ⟨_, fun {i j} n => Disjoint.mono (Subset.trans (r i) inter_subset_right)
       (Subset.trans (r j) inter_subset_right) (b trivial trivial n),
     fun j => ⟨(q j).1, (q j).2.1,
        Subset.trans (r j) inter_subset_left⟩⟩

variable {O : Set complexTwoSpace} {R K : J → Set complexTwoSpace}
 {t : J → circleMap} {a : J → Finset circleMap} {j k : J}

omit [Finite J] in
lemma RelativeFillingData.exists_common_transport_support (h : RelativeFillingData O R t a) (j : J) :
 ∃ W : Set complexTwoSpace, IsCompact W ∧ W ⊆ availableOpenSet O R j ∧ ∀ x ∈ a j, TrivialBoundaryTransport W x := by
 choose w d p q using fun x :↥(a j) => (h.boundsDisks j x x.prop).exists_compact_support
 exact ⟨_, isCompact_iUnion d, iUnion_subset p, fun x m =>
     (q ⟨x, m⟩).mono (subset_iUnion ..)⟩

lemma RelativeFillingData.thicken_transport_supports {W} (h : RelativeFillingData O R t a)
  (c : IsClosed W) (u :∀ j, Disjoint (R j) W) :
 ∃ K : J → Set complexTwoSpace, Pairwise (Disjoint on K) ∧
   (∀ j, K j ∈ 𝓝ˢ (R j) ∧ IsCompact (K j) ∧ Disjoint (K j) W) ∧
    ∀ j,∀ x ∈ a j, TrivialBoundaryTransport (availableOpenSet O K j) x := by
 choose s p z d using h.exists_common_transport_support
 let m j := Wᶜ ∩ availableOpenSet univ s j
 have r (j) : m j ∈ 𝓝ˢ (R j) := by
    refine inter_mem (c.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp (u j)))
        ((availableOpenSet_open isOpen_univ p).mem_nhdsSet.mpr fun y i => ⟨trivial,?_⟩)
    intro a
    obtain ⟨_, n, b⟩ := mem_iUnion₂.mp a
    exact disjoint_left.mp (availableOpenSet_ne (Ne.symm n)) (z _ b) i

 obtain ⟨K, g, w⟩ := exists_disjoint_compact_neighborhoods R h.compactObstacles h.disjoint r
 refine ⟨_, g, fun j => ⟨(w j).1, (w j).2.1,
     disjoint_left.mpr (fun _ x => ((w j).2.2 x).1)⟩,?_⟩
 intro j x n
 refine (d _ _ n).mono fun _ i => ⟨(z _ i).1,?_⟩
 intro y
 obtain ⟨k, e, v⟩ := mem_iUnion₂.mp y
 exact disjoint_left.mp (availableOpenSet_ne (Ne.symm e)) ((w k).2.2 v).2 i

omit [Finite J] in
lemma SpanningDisk.exists_disk_with_homotopic_boundary {x : unitCircle → complexTwoSpace}
    {V U : Set complexTwoSpace} {r : ℂ → complexTwoSpace}
 (w : SpanningDisk V x r)
 (v : IsOpen V) (m : IsOpen U) (b : range x ⊆ U) :
 ∀ᶠg in compactOpenNhds closedUnitDisk r,ContinuousOn g closedUnitDisk→ MapsTo g closedUnitDisk V ∧ HomotopicOn x (restrictedFamily g) univ U:=by
 have i:∀ᶠg in compactOpenNhds closedUnitDisk r,MapsTo g closedUnitDisk V:=
      compactOpenNhds_open isCompact_closedUnitDisk le_rfl v w.mapsTo
 have a := (compactOpenNhds_pull (K := closedUnitDisk) (L := (univ : Set unitCircle)) Subtype.val
      continuous_subtype_val.continuousOn (fun t _ => circle_mem_closedDisk t)).eventually
    (compactOpenNhds_rel isCompact_univ
      (f := r ∘ (Subtype.val : unitCircle → ℂ))
      (continuousInto_disk_boundary w.continuousOn w.mapsTo).continuous.continuousOn
      m (fun _ _ => b ⟨_, (congr_fun w.boundary_eq _).symm⟩))
 exact (i.and a).mono fun g h c =>
    ⟨h.1, (h.2
          (c.comp continuous_subtype_val.continuousOn fun _ _ => circle_mem_closedDisk _) _ (fun _ t => t.2.elim)
        ).congrNear (fun _ _ => (congr_fun w.boundary_eq _).symm) (fun _ _ => rfl)⟩

variable {I : Type}[Finite I] {d : I → ambientSelfMap}
lemma RelativeFillingData.exists_disjointBoundaryData (h : RelativeFillingData O R t a)
  (b : GenericDiskFamily d univ O) (e : BoundaryOutside d univ O)
  (dR :∀ j, Disjoint (R j) (diskImages d univ)) :
 ∃ K g, g ∘ Sum.inl = d ∧ DisjointBoundaryData O R K t a g univ := by
 obtain ⟨K, z, m, v⟩ := h.thicken_transport_supports b.isCompact_diskImages.isClosed dR
 have c := fun j => (m j).2.1
 choose u w using fun x : auxiliaryIndices a => (v x.1 _ x.2.prop).exists_spanningDisk
 have a1 (x : auxiliaryIndices a) :
    ∀ᶠf in compactOpenNhds closedUnitDisk (u x),ContinuousOn f closedUnitDisk→
     MapsTo f closedUnitDisk (availableOpenSet O K x.1) ∧
     HomotopicOn x.2.val (restrictedFamily f) univ (O ∩ K x.1) := by
   refine ((w x).exists_disk_with_homotopic_boundary (availableOpenSet_open h.openDomain c)
      (h.openDomain.inter (isOpen_interior (s := K x.1))) ?_).mono
     fun _ y l => ⟨(y l).1, (y l).2.weaken le_rfl (inter_subset_inter_right _ interior_subset) le_rfl⟩
   rintro _ ⟨p, rfl⟩
   obtain ⟨i, j⟩ := (h.auxiliaryPaths _ _ x.2.prop).mapsInto p
   exact ⟨i, mem_interior_iff_mem_nhds.mpr
      (mem_nhdsSet_iff_forall.mp (m _).1 _ j)⟩

 obtain ⟨g, t', b', a'⟩ := b.extend_with_vanishing_disks (fun _ => (w _).continuousOn) a1
 have j (x) := a' x (b'.continuousOn_diskMap (mem_univ _))
 refine ⟨_, _, t', c, z, fun k => subset_of_mem_nhdsSet (m k).1, by simp,?_,
    b'.mono (subset_univ _) le_rfl, (boundaryOutside_range_iff ..).mpr (t' ▸ e),
    fun k _ x => ⟨fun p y => ((j ⟨k, x⟩).1 y).1, (j ⟨k, x⟩).2⟩⟩
 intro k
 refine disjoint_right.mpr ?_
 rintro _ ⟨⟨y, u⟩, l, rfl⟩
 cases y with
 | inl i =>
    have p : Disjoint (K k) (diskImages (g ∘ Sum.inl) univ) := t' ▸ (m k).2.2
    exact disjoint_right.mp p ⟨(i, _), ⟨trivial, l.2⟩, rfl⟩
 | inr x =>
    have p : x.1 ∈ univ\{k} := l.1
    exact disjoint_left.mp (availableOpenSet_ne p.2) ((j x).1 l.2)

/-- Each filling has a separate compact support containing its prescribed initial data. -/
theorem RelativeFillingData.realize_fillings (h : RelativeFillingData O R t a)
  (b : GenericDiskFamily d univ O) (e : BoundaryOutside d univ O)
  (dR :∀ j, Disjoint (R j) (diskImages d univ)) :
 ∃ g K, GenericDiskFamily g univ O ∧ BoundaryOutside g univ O ∧ RelativeDiskPerturbation d g univ O ∧
   Pairwise (Disjoint on K) ∧
   ∀ j, R j ⊆ K j ∧ K j ⊆ R j ∪ O ∧ Disjoint (K j) (diskImages g univ) ∧
        IsCompact (K j) ∧ TrivialBoundaryTransport (K j ∩ O) (t j) := by
 obtain ⟨_, _, rfl, q⟩ := h.exists_disjointBoundaryData b e dR
 obtain ⟨K, l, v, x⟩ := q.remove_all_boundaries h
 refine ⟨l ∘ Sum.inl, _,
   v.genericDisks.reindex Sum.inl_injective activeIndices_base rfl, (boundaryOutside_range_iff ..).mp v.boundaryOutside,
    (relativeDiskPerturbation_range_iff ..).mp x, v.disjoint, fun i =>?_⟩
 have w := v.unchanged _ (notMem_empty i)
 rw [←diskImages_range]
 exact ⟨v.obstacles_subset i, w.1, (v.avoids i).mono_right (diskImages_mono _ activeIndices_base), v.compact i, w.2⟩

end DifferentialTopology.Handles

end

end

end OAI
