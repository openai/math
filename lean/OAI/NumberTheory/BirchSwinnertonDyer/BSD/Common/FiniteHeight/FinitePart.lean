module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Finite part over a complete trait

A separated finite-type scheme over a complete trait, with both fibers finite,
has an open-and-closed subscheme finite over the trait containing the special fiber.

* In the affine case take the spectrum of the adic completion. This is a
  finite module over the DVR, and is a quotient of the original algebra.
  Indeed, take a finite set of generators mod the uniformizer;
  their lifts span the completion by successive approximation.
  The resulting closed immersion is flat, hence an open immersion.
* We reduce to the affine case using Zariski's main theorem and prime avoidance.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight

universe u

section completion
open Function AdicCompletion

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (I : Ideal R)
  [IsAdicComplete I R]

lemma precomplete_finite (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsPrecomplete I M := by
  have h : Surjective (algebraMap R (AdicCompletion I R)) :=
    of_surjective_iff.mpr inferInstance
  refine of_surjective_iff.mp fun x => ?_
  obtain ⟨x,rfl⟩ := ofTensorProduct_surjective_of_finite I M x
  obtain ⟨x,rfl⟩ := TensorProduct.mk_surjective R _ _ h x
  exact ⟨x, by rw [TensorProduct.mk_apply, ofTensorProduct_tmul, one_smul]⟩

lemma finite_of_complete {B M : Type u}
    [AddCommGroup B] [AddCommGroup M] [Module R B] [Module R M]
    [IsHausdorff I B] [Module.Finite R M]
    (f : A →ₗ[R] B) (q : B →ₗ[R] M) (hk : q.ker ≤ I • ⊤)
    (h : Surjective (q ∘ₗ f)) : Module.Finite R B ∧ Surjective f := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R M
  obtain ⟨l,rfl⟩ := Module.projective_lifting_property _ g h
  have hfl : Surjective (f ∘ₗ l) := by
    have := precomplete_finite I (Fin n → R)
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z,hz⟩ := hg (q y)
    refine ⟨z, (Submodule.Quotient.eq _).mpr (hk ?_)⟩
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hz
  exact ⟨.of_surjective _ hfl, Surjective.of_comp hfl⟩

local notation "J" => I.map (algebraMap R A)
local notation "A'" => AdicCompletion J A

lemma completion_finite [IsNoetherianRing A] (h : Module.Finite R (A ⧸ J)) :
    Module.Finite R A' ∧ Surjective (algebraMap A A') := by
  have : IsHausdorff I A' :=
    IsHausdorff.map_algebraMap_iff.mp ((inferInstance) : (IsHausdorff J A'))
  refine finite_of_complete I (IsScalarTower.toAlgHom R A A').toLinearMap
    ((evalOneₐ J).toLinearMap.restrictScalars R) ?_ ?_
  · rw [Ideal.smul_top_eq_map, IsScalarTower.algebraMap_eq R A A', ← Ideal.map_map,
      ← ker_evalOneₐ_eq_map J (J).fg_of_isNoetherianRing]
    exact le_rfl
  · rintro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨x,(evalOneₐ J).commutes x⟩

end completion

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
variable {X : Scheme.{u}}

section
variable {R : Type u} [CommRing R] [IsLocalRing R]
local notation "S" => Spec (CommRingCat.of R)
local notation "spMap" f:max => Spec.map (CommRingCat.ofHom f)

variable {A : Type u} [CommRing A] [Algebra R A]
local notation "J" => Ideal.map (algebraMap R A) (maximalIdeal R)

lemma special_finite (h : LocallyQuasiFinite (spMap (algebraMap R A))) :
    Module.Finite R (A ⧸ J) := by
  let i := spMap (Ideal.Quotient.mk J)
  let j := spMap (residue R)
  let g := spMap (algebraMap R (A ⧸ J))
  have : IsClosedImmersion i := .spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion j := .spec_of_surjective _ (residue_surjective (R := R))
  have : LocallyQuasiFinite g := by
    unfold g
    rw [IsScalarTower.algebraMap_eq R A (A ⧸ J), CommRingCat.ofHom_comp, Spec.map_comp]
    change LocallyQuasiFinite (i ≫ _)
    infer_instance
  have e : ∃ f, f ≫ j = g := by
    have hk (x : R) (hx : x ∈ maximalIdeal R) : algebraMap R (A ⧸ J) x = 0 := by
      rw [IsScalarTower.algebraMap_apply R A]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    let k : ResidueField R →+* (A ⧸ J) := Ideal.Quotient.lift _ _ hk
    exact ⟨spMap k,(Spec.map_comp _ _).symm⟩
  obtain ⟨f,e⟩ := e
  have : LocallyQuasiFinite (f ≫ j) := e.symm ▸ this
  have := LocallyQuasiFinite.of_comp f j
  have := IsFinite.of_locallyQuasiFinite f
  have : IsFinite g := e ▸ (inferInstance : IsFinite (f ≫ j))
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp this)

def HasPart (f : X ⟶ S) : Prop :=
  ∃ (Y : Scheme.{u}) (i : Y ⟶ X), IsOpenImmersion i ∧ IsFinite (i ≫ f) ∧
    ∀ x : X, f x = closedPoint R → x ∈ Set.range i

local notation "A'" => AdicCompletion J A

lemma spec_hasPart [IsAdicComplete (maximalIdeal R) R] [IsNoetherianRing A]
    (h : LocallyQuasiFinite (spMap (algebraMap R A))) :
    HasPart (spMap (algebraMap R A)) := by
  obtain ⟨hfin,hq⟩ := completion_finite _ (special_finite h)
  let i := spMap (algebraMap A A')
  have : IsClosedImmersion i := .spec_of_surjective _ hq
  have : Flat i := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  refine ⟨_,i,.of_flat_of_mono _,?_,?_⟩
  · unfold i
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
  · intro x hx
    have he : x.asIdeal.comap (algebraMap R A) = maximalIdeal R :=
      congrArg PrimeSpectrum.asIdeal hx
    have hj : J ≤ x.asIdeal := Ideal.map_le_iff_le_comap.mpr he.ge
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A A'))
    rw [range_comap_of_surjective _ _ hq]
    intro a ha
    have : algebraMap A A' a = 0 := ha
    apply hj
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact ((AdicCompletion.evalOneₐ J).commutes a).symm.trans (by rw [this,map_zero])

lemma affine_hasPart [IsAdicComplete (maximalIdeal R) R] [IsNoetherianRing R]
    [IsAffine X] (f : X ⟶ S) [LocallyOfFiniteType f] [LocallyQuasiFinite f] : HasPart f := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨_,isAffineOpen_top X⟩
  let g := X.isoSpec.inv ≫ f
  have hg : LocallyQuasiFinite g := by unfold g; infer_instance
  let a := Spec.preimage g
  have e : Spec.map a = g := Spec.map_preimage _
  let := a.hom.toAlgebra
  have hp : HasPart (Spec.map a) :=
    spec_hasPart (A := Γ(X, ⊤)) (show LocallyQuasiFinite (Spec.map a) by rwa [e])
  rw [e] at hp
  obtain ⟨Y,i,_,hf,hi⟩ := hp
  refine ⟨Y,i ≫ X.isoSpec.inv,inferInstance,by rw [Category.assoc]; exact hf,?_⟩
  intro x hx
  obtain ⟨x,rfl⟩ := X.isoSpec.inv.surjective x
  obtain ⟨x,rfl⟩ := hi x (by simpa only [g,Scheme.Hom.comp_apply])
  exact ⟨x,Scheme.Hom.comp_apply _ _ _⟩

end

open PrimeSpectrum in
lemma finite_open_basic {A : Type u} [CommRing A]
    (s : Set (PrimeSpectrum A)) (hs : IsOpen s) (hf : s.Finite) :
    ∃ a : A, s = ↑(basicOpen a) := by
  have h : ¬ (vanishingIdeal sᶜ : Set A) ⊆ ⋃ p ∈ s, p.asIdeal := by
    intro h
    obtain ⟨p,hp⟩ : s.Nonempty := by
      obtain ⟨p,hp,_⟩ := Set.mem_iUnion₂.mp (h (vanishingIdeal sᶜ).zero_mem)
      exact ⟨p,hp⟩
    obtain ⟨q,hq,hqq⟩ := (Ideal.subset_union_prime_finite hf p p
      (f := asIdeal) (fun _ _ _ _ => inferInstance)).mp h
    have : q ∈ zeroLocus (vanishingIdeal sᶜ : Set A) := hqq
    rw [zeroLocus_vanishingIdeal_eq_closure,hs.isClosed_compl.closure_eq] at this
    exact this hq
  obtain ⟨a,ha,hb⟩ := Set.not_subset.mp h
  refine ⟨a, Set.ext fun p => ⟨fun hp hm => hb (Set.mem_iUnion₂.mpr ⟨p,hp,hm⟩),
    fun hm => by_contra fun hp => hm ((mem_vanishingIdeal _ _).mp ha p hp)⟩⟩

lemma affine_of_open {R : CommRingCat.{u}} [Finite X] (i : X ⟶ Spec R)
    [IsOpenImmersion i] : IsAffine X := by
  have : IsAffineOpen i.opensRange := by
    obtain ⟨a,e⟩ := finite_open_basic (A := R) i.opensRange.1 i.opensRange.2
      (Set.finite_range i)
    have : i.opensRange = PrimeSpectrum.basicOpen a := SetLike.coe_injective e
    rw [this]
    exact .Spec_basicOpen a
  have : IsAffine i.opensRange := this
  exact isAffine_of_isAffineHom i.isoOpensRange.hom

/-- A separated scheme, locally of finite type over an affine, with finitely
many points is affine. -/
public theorem affine_of_finite {Y : Scheme.{u}} [IsAffine Y] [Finite X]
    (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f] : IsAffine X := by
  have := LocallyQuasiFinite.of_finite_preimage_singleton f fun _ => Set.toFinite _
  have := isAffine_of_isAffineHom f.fromNormalization
  exact affine_of_open (f.toNormalization ≫ f.normalization.isoSpec.hom)

variable {R : Type u} [CommRing R] [IsLocalRing R]
local notation "S" => Spec (CommRingCat.of R)

/-- Finite open part containing the special fiber. -/
public theorem finite_part [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite X] (f : X ⟶ S) [LocallyOfFiniteType f] [IsSeparated f] :
    ∃ U : X.Opens, IsFinite (U.ι ≫ f) ∧ ∀ x, f x = closedPoint R → x ∈ U := by
  have := affine_of_finite f
  have := LocallyQuasiFinite.of_finite_preimage_singleton f fun _ => Set.toFinite _
  obtain ⟨Y,i,_,hf,h⟩ := affine_hasPart f
  refine ⟨i.opensRange, ?_,h⟩
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite i.isoOpensRange.hom,
    ← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
  exact hf

public lemma into_open (f : X ⟶ S) {U : X.Opens} (hu : ∀ x, f x = closedPoint R → x ∈ U)
    {T : Scheme.{u}} (g : T ⟶ X) [UniversallyClosed (g ≫ f)] (x : T) : g x ∈ U := by
  by_contra hn
  let s := g ⁻¹' (U : Set X)ᶜ
  have hs := (g ≫ f).isClosedMap s (U.2.isClosed_compl.preimage g.continuous)
  obtain ⟨y,hy,ey⟩ := (specializes_closedPoint _).mem_closed hs
    (Set.mem_image_of_mem _ (show x ∈ s from hn))
  exact hy (hu _ (by simpa only [Scheme.Hom.comp_apply] using ey))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight
