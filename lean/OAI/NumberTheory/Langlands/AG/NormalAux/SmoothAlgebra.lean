module

public import OAI.NumberTheory.Langlands.AG.NormalDefs
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.TorsionFree
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Smoothness and normality (algebra)

Smooth algebras over an integrally closed domain are locally
integrally closed domains. For the polynomial and étale maps we use
integral closure commuting with smooth base change, applied to the
generic point.
-/

namespace OAI.NumberTheory.Langlands.AG.NormalAux

open TensorProduct

variable (R S K : Type) [CommRing R] [CommRing S] [CommRing K] [Algebra R S] [Algebra R K]

lemma closedIn_tensor [Algebra.Smooth R S] (h : IsIntegrallyClosedIn R K) :
    IsIntegrallyClosedIn S (S ⊗[R] K) := by
  obtain ⟨hi, h⟩ := isIntegrallyClosedIn_iff.mp h
  refine isIntegrallyClosedIn_iff.mpr
    ⟨Algebra.TensorProduct.includeLeft_injective (S := R) hi, ?_⟩
  let T := integralClosure R K
  have hs : Function.Surjective (algebraMap S (S ⊗[R] T)) := by
    intro x
    induction x with
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨_, map_add _ a b⟩
    | tmul x t =>
      obtain ⟨r, hr⟩ := h t.property
      obtain rfl : t = r • (1:T) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact Subtype.ext hr.symm
      exact ⟨r • x, smul_tmul r x (1:T)⟩
  intro x hx
  obtain ⟨t, ht⟩ := toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K) |>.2
    ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := hs t
  rw [AlgHom.commutes] at ht
  exact ⟨a, congrArg Subtype.val ht⟩

variable [IsDomain R] [IsIntegrallyClosed R]


lemma polynomial (σ : Type) [Finite σ] : IsIntegrallyClosed (MvPolynomial σ R) := by
  let A := MvPolynomial σ R
  have : Algebra.Smooth R A := {}
  let B := A ⊗[R] FractionRing R
  have : IsIntegrallyClosedIn A B := closedIn_tensor _ _ _ inferInstance
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (isIntegrallyClosedIn_iff.mp this).1
  let e : B ≃+* MvPolynomial σ (FractionRing R) :=
    (Algebra.TensorProduct.comm ..).toRingEquiv.trans (MvPolynomial.algebraTensorAlgEquiv ..).toRingEquiv
  have : IsDomain B := e.injective.isDomain _
  have : IsIntegrallyClosed B := .of_equiv e.symm
  exact .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ B


open PrimeSpectrum

omit [IsDomain R] [IsIntegrallyClosed R] in
open Polynomial in
lemma preconnected [PreconnectedSpace (PrimeSpectrum R)]
    (h : IsIntegrallyClosedIn R S) : PreconnectedSpace (PrimeSpectrum S) := by
  obtain ⟨hi, hu⟩ := isIntegrallyClosedIn_iff.mp h
  apply preconnectedSpace_iff_clopen.mpr
  rintro s hs
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
  obtain ⟨a, rfl⟩ := hu (show IsIntegral R e from by
    refine ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C _), ?_⟩
    rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, map_one, mul_sub, he, mul_one, sub_self])
  have ha : IsIdempotentElem a := hi ((map_mul ..).trans he)
  change (comap (algebraMap R S) ⁻¹' (basicOpen a : Set _)) = ∅ ∨
    (comap (algebraMap R S) ⁻¹' (basicOpen a : Set _)) = Set.univ
  have hc := PrimeSpectrum.isClopen_iff.mpr ⟨a, ha, rfl⟩
  rcases preconnectedSpace_iff_clopen.mp inferInstance _ hc with h|h
  · left; rw [h, Set.preimage_empty]
  · right; rw [h, Set.preimage_univ]

section
variable [Algebra.Etale R S]

lemma generic :
    IsIntegrallyClosedIn S (S ⊗[R] FractionRing R) ∧
    IsArtinianRing (S ⊗[R] FractionRing R) ∧ IsReduced (S ⊗[R] FractionRing R) := by
  refine ⟨closedIn_tensor _ _ _ inferInstance, ?_⟩
  let F := FractionRing R
  let B := F ⊗[R] S
  let e := (Algebra.TensorProduct.comm R S F).toRingEquiv
  have := Algebra.FormallyUnramified.finite_of_free F B
  have := IsArtinianRing.of_finite F B
  have := Algebra.FormallyUnramified.isReduced_of_field F B
  exact ⟨e.symm.isArtinianRing, ⟨fun _ h => e.injective ((h.map e).eq_zero.trans (map_zero _).symm)⟩⟩

include R in
lemma etale_connected [Nontrivial S] [PreconnectedSpace (PrimeSpectrum S)] :
    IsDomain S ∧ IsIntegrallyClosed S := by
  let B := S ⊗[R] FractionRing R
  obtain ⟨h, h', h''⟩ := generic R S
  have hi := (isIntegrallyClosedIn_iff.mp h).1
  have : Nontrivial B := hi.nontrivial
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have := preconnected _ _ h
  have hf : IsField B := PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
    (Set.subsingleton_univ_iff.mp isPreconnected_univ.subsingleton)
  let := hf.toField
  exact ⟨hi.isDomain _, .of_isIntegrallyClosedIn _ B⟩

lemma exists_preconnected {ι : Type} [Finite ι] {f : ι → PrimeSpectrum S} (hf : DenseRange f)
    (p : PrimeSpectrum S) : ∃ r : S, p ∈ basicOpen r ∧ IsPreconnected (basicOpen r : Set (PrimeSpectrum S)) := by
  let I := {i // ¬ f i ⤳ p}
  let t := ⋃ i : I, closure {f i.val}
  have ht : IsClosed t := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hp : p ∈ tᶜ := by
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact i.property (specializes_iff_mem_closure.mpr hi)
  obtain ⟨_, ⟨r, rfl⟩, hr, hs⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp ht.isOpen_compl
  have hgen (i) (hi : f i ∈ basicOpen r) : f i ⤳ p := by
    by_contra hn
    exact hs hi (Set.mem_iUnion.mpr ⟨⟨i, hn⟩, subset_closure rfl⟩)
  refine ⟨r, hr, ?_⟩
  intro u v hu hv huv hu' hv'
  rcases huv hr with h|h
  · obtain ⟨i, hi, hi'⟩ := hf.exists_mem_open ((basicOpen r).isOpen.inter hv) hv'
    exact ⟨_, hi, (hgen i hi).mem_open hu h, hi'⟩
  · obtain ⟨i, hi, hi'⟩ := hf.exists_mem_open ((basicOpen r).isOpen.inter hu) hu'
    exact ⟨_, hi, hi', (hgen i hi).mem_open hv h⟩

include R in
lemma etale (p : PrimeSpectrum S) :
    ∃ r : S, p ∈ basicOpen r ∧ IsDomain (Localization.Away r) ∧
      IsIntegrallyClosed (Localization.Away r) := by
  obtain ⟨hi, ha, -⟩ := generic R S
  let f := algebraMap S (S ⊗[R] FractionRing R)
  have hf : DenseRange (comap f) := (denseRange_comap_iff_ker_le_nilRadical f).mpr (by
    intro x hx
    obtain rfl : x = 0 := (isIntegrallyClosedIn_iff.mp hi).1
      (((RingHom.mem_ker ..).mp hx).trans (map_zero _).symm)
    exact Ideal.zero_mem _)
  obtain ⟨r, hr, h⟩ := exists_preconnected S hf p
  let A := Localization.Away r
  have : PreconnectedSpace (PrimeSpectrum A) := by
    rw [preconnectedSpace_iff_univ,
      ← (localization_away_isOpenEmbedding A r).isInducing.isPreconnected_image,
      Set.image_univ, localization_away_comap_range A r]
    exact h
  obtain ⟨q, -⟩ := (localization_away_comap_range A r).ge hr
  have := q.nontrivial
  have := Algebra.Etale.comp R S A
  exact ⟨r, hr, etale_connected R A⟩


end

include R in
public lemma smooth [Algebra.Smooth R S] (p : PrimeSpectrum S) :
    ∃ (f : S) (g : Localization.Away f),
      IsDomain (Localization.Away g) ∧ IsIntegrallyClosed (Localization.Away g) ∧
      ∃ q, comap (algebraMap S (Localization.Away f)) (comap (algebraMap _ (Localization.Away g)) q) = p := by
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := R) (p := p.asIdeal)
  obtain ⟨z, rfl⟩ := (localization_away_comap_range (Localization.Away f) f).ge (show p ∈ basicOpen f from hf)
  have := polynomial R (Fin n)
  obtain ⟨g, hg, hd, hn⟩ := etale (MvPolynomial (Fin n) R) _ z
  obtain ⟨q, rfl⟩ := (localization_away_comap_range (Localization.Away g) g).ge hg
  exact ⟨f, g, hd, hn, q, rfl⟩

open scoped nonZeroDivisors

omit [IsIntegrallyClosed R] in
public lemma descend
    (h : ∀ p : PrimeSpectrum R, ∃ (B : Type) (_ : CommRing B) (φ : R →+* B),
      φ.Flat ∧ IsDomain B ∧ IsIntegrallyClosed B ∧ p ∈ Set.range (comap φ)) :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj R⁰ x
  change x * algebraMap _ _ (b:R) = algebraMap _ _ a at he
  suffices a ∈ Ideal.span {(b:R)} by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp this
    refine ⟨y, (IsLocalization.map_units (FractionRing R) b).mul_right_cancel ?_⟩
    rw [he, map_mul, mul_comm]
  apply mem_of_near
  intro p
  obtain ⟨B, _, φ, hφ, _, _, q, rfl⟩ := h p
  let := φ.toAlgebra
  have : Module.Flat R B := hφ
  let j : FractionRing R →ₐ[R] FractionRing B :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId _ _) (by
      change Function.Injective (algebraMap R (FractionRing B))
      rw [IsScalarTower.algebraMap_eq R B]
      exact (IsFractionRing.injective B (FractionRing B)).comp (FaithfulSMul.algebraMap_injective R B))
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral B (j x) from (hx.map j).tower_top)
  apply (IsBC.ringHom φ).nearMem hφ q
  change algebraMap R B a ∈ (Ideal.span {(b:R)}).map (algebraMap R B)
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  refine ⟨z, IsFractionRing.injective B (FractionRing B) ?_⟩
  rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hz,
    ← j.commutes, ← he, map_mul, j.commutes, mul_comm]

end OAI.NumberTheory.Langlands.AG.NormalAux
