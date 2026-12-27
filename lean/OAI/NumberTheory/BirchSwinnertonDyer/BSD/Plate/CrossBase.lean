module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CrossSmooth

/-!
# Locus in the base for relative crossing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Sch
variable {I J : Type}
variable {k K : Type} [Field k] [Field K]

variable {X : Sch R} [Smooth X.scheme.hom]

namespace Cut

/-- Bad primes in the base. -/
def badBase (C : I → Cut X) : Set (PrimeSpectrum R) :=
  X.scheme.hom '' (crossLocus C : Set _)ᶜ

omit [Smooth X.scheme.hom] in
lemma isClosed_badBase [UniversallyClosed X.scheme.hom] (C : I → Cut X) :
    IsClosed (badBase C) :=
  X.scheme.hom.isClosedMap _ (crossLocus C).isOpen.isClosed_compl

variable [Finite I]

lemma badBase_bc (C : I → Cut X) (a : R →+* S) :
    badBase (fun i => (C i).bc a) = PrimeSpectrum.comap a ⁻¹' badBase C := by
  have : Smooth (X.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc a) inferInstance
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨X.bcProj a x,?_,?_⟩
    swap; rw [← Scheme.Hom.comp_apply,(X.isPullback_bc a).w]; rfl
    obtain ⟨_,_,_,y,rfl⟩ := exists_support_field x
    rw [Set.mem_compl_iff, SetLike.mem_coe, support_bc, mem_crossLocus]
    rw [Set.mem_compl_iff, SetLike.mem_coe, mem_crossLocus] at hx
    exact hx
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,rfl,rfl⟩ := Scheme.exists_preimage_of_isPullback (X.isPullback_bc a) x p h
    refine ⟨z,?_,rfl⟩
    obtain ⟨_,_,_,y,rfl⟩ := exists_support_field z
    rw [Set.mem_compl_iff, SetLike.mem_coe, support_bc, mem_crossLocus] at hx
    rw [Set.mem_compl_iff, SetLike.mem_coe, mem_crossLocus]
    exact hx


lemma cross_iff_badBase (C : I → Cut X) : Cross C ↔ badBase C = ∅ := by
  rw [badBase, Set.image_eq_empty, Set.compl_empty_iff]
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨_,_,_,y,rfl⟩ := exists_support_field x
    exact (mem_crossLocus y).mpr (h.atPt y)
  · exact fun h => ⟨fun x => (mem_crossLocus x).mp (h.ge (Set.mem_univ _))⟩

lemma cross_bc_iff (C : I → Cut X) (a : R →+* S) :
    Cross (fun i => (C i).bc a) ↔ Set.range (PrimeSpectrum.comap a) ⊆ (badBase C)ᶜ := by
  have : Smooth (X.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc a) inferInstance
  rw [cross_iff_badBase, badBase_bc, Set.eq_empty_iff_forall_notMem, Set.range_subset_iff]
  rfl


lemma exists_basic [UniversallyClosed X.scheme.hom] (C : I → Cut X)
    [IsLocalRing S] (a : R →+* S) (h : Cross (fun i => (C i).bc a)) :
    ∃ r : R, IsUnit (a r) ∧ ∀ {T : Type} [CommRing T] (b : R →+* T), IsUnit (b r) →
      Cross (fun i => (C i).bc b) := by
  rw [cross_bc_iff] at h
  obtain ⟨_,⟨r,rfl⟩,hr,hle⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (h (Set.mem_range_self (IsLocalRing.closedPoint S))) (isClosed_badBase C).isOpen_compl
  refine ⟨r, by_contra fun hu => hr hu, fun b hb => (cross_bc_iff C b).mpr ?_⟩
  rintro _ ⟨p,rfl⟩
  apply hle
  exact fun hr => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr hb)

end Cut

namespace GeoOps

open TopologicalSpace

omit [Smooth X.scheme.hom] in
lemma avoid_generic [IsDomain R] [NoetherianSpace X.scheme.left]
    (V W : X.scheme.left.Opens)
    (h : ∀ (K : Type) [Field K] (i : R →+* K), Function.Injective i →
      ∀ x : X.pt i, X.support x ∈ V → X.support x ∈ W) :
    ∃ r : R, r ≠ 0 ∧ ∀ (K : Type) [Field K] (i : R →+* K), i r ≠ 0 →
      ∀ x : X.pt i, X.support x ∈ V → X.support x ∈ W := by

  have point {K : Type} [Field K] {i : R →+* K} (x : X.pt i) (r : R) :
      X.scheme.hom (X.support x) ∈ PrimeSpectrum.basicOpen r ↔ i r ≠ 0 := by
    rw [support, ← Scheme.Hom.comp_apply, probe_over]
    change ¬ ¬ IsUnit (i r) ↔ _
    simp
  let f := V.ι ≫ X.scheme.hom
  let B := (V.ι ⁻¹' (W : Set _))ᶜ
  let p : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have : p ∉ closure (f '' B) := by
    intro hp
    have : NoetherianSpace (V : Scheme) := inferInstanceAs (NoetherianSpace (V : Set X.scheme.left))
    obtain ⟨⟨z,hv⟩,hw,hs⟩ := specializes_of_closure_image f
      ((W.isOpen.preimage V.ι.continuous).isClosed_compl) p hp
    obtain ⟨K,_,i,x,rfl⟩ := exists_support_field z
    apply hw
    refine h K i ?_ x hv
    rw [injective_iff_map_eq_zero]
    intro r e
    by_contra hr
    exact (point x r).mp (hs.mem_open (PrimeSpectrum.basicOpen r).isOpen hr) e
  obtain ⟨_,⟨r,rfl⟩,hr,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_compl this) isClosed_closure.isOpen_compl
  refine ⟨r,hr,fun K _ i hi x hv => ?_⟩
  by_contra hw
  exact hsub ((point x r).mpr hi) (subset_closure ⟨⟨_,hv⟩,hw,rfl⟩)

end GeoOps
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
