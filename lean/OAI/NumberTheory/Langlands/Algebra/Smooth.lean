module

public import OAI.RingTheory.Langlands.IsRegularLocalRing.Local
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Flat

/-!
# Smoothness and regularity

The converse over perfect fields is by cutting down a localized polynomial
ring one local parameter at a time. Each cut preserves formal smoothness,
by the cotangent criterion.
-/

public section

open IsLocalRing Function
open TensorProduct KaehlerDifferential

namespace OAI.NumberTheory.Langlands.Algebra
open _root_.Algebra
open Langlands

variable {k R S : Type*} [Field k] [CommRing R] [CommRing S]

section Parameter

variable (k) [Algebra k R] [FormallySmooth k R]


lemma exists_functional_d [IsLocalRing R] [hr : FormallySmooth k (ResidueField R)]
    {x : R} (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2) :
    ∃ L : Ω[R⁄k] →ₗ[R] R, L (D k R x) = 1 := by
  let K := ResidueField R
  have surj : Surjective (algebraMap R K) := residue_surjective
  obtain ⟨l,hl⟩ := (FormallySmooth.iff_split_injection surj).mp hr
  have h : (1 : K) ⊗ₜ[R] D k R x ≠ 0 := by
    intro h
    have e : RingHom.ker (algebraMap R K) = maximalIdeal R := ker_residue
    have hx0 : x ∈ RingHom.ker (algebraMap R K) := e.symm ▸ hx
    have hy := LinearMap.congr_fun hl.symm (Ideal.toCotangent _ ⟨x,hx0⟩)
    simp only [LinearMap.comp_apply, kerCotangentToTensor_toCotangent, h, map_zero,
      LinearMap.id_apply, Ideal.toCotangent_eq_zero, e] at hy
    exact hx' hy
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K h
  obtain ⟨g,hg⟩ := Module.projective_lifting_property (Algebra.linearMap R K)
    (f.restrictScalars R ∘ₗ TensorProduct.mk R _ _ 1) surj
  have hgx : residue R (g (D k R x)) = 1 := (LinearMap.congr_fun hg _).trans hf
  obtain ⟨a,ha⟩ := (isUnit_of_map_unit (residue R) (g (D k R x)) (hgx.symm ▸ isUnit_one)).exists_left_inv
  exact ⟨a • g, ha⟩

lemma FormallySmooth.parameter {x : R} (L : Ω[R⁄k] →ₗ[R] R)
    (hx : L (D k R x) = 1) : FormallySmooth k (R ⧸ Ideal.span {x}) := by
  let I := Ideal.span {x}
  let T := R ⧸ I
  let J := RingHom.ker (algebraMap R T)
  have e : J = I := Ideal.mk_ker
  let z : J := ⟨x,e.symm ▸ Ideal.mem_span_singleton_self _⟩
  let g : T →ₗ[R] J.Cotangent := Submodule.liftQ I
    (LinearMap.toSpanSingleton _ _ (J.toCotangent z))
    (fun _ ha => Ideal.Cotangent.smul_eq_zero_of_mem (e.ge ha) _)
  have hg : g 1 = J.toCotangent z := one_smul R (J.toCotangent z)
  let h := ((Algebra.linearMap R T ∘ₗ L).liftBaseChange T).restrictScalars R
  refine (FormallySmooth.iff_split_injection (P := R) Ideal.Quotient.mk_surjective).mpr ⟨g ∘ₗ h, ?_⟩
  have h1 : h (kerCotangentToTensor k R T (J.toCotangent z)) = 1 := by
    rw [kerCotangentToTensor_toCotangent]
    simp [h,z,hx]
  refine LinearMap.ext fun y => ?_
  obtain ⟨⟨y,hy⟩,rfl⟩ := J.toCotangent_surjective y
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (e.le hy)
  have : (⟨x*a,hy⟩ : J) = a • z := Subtype.ext (mul_comm x a)
  rw [this,map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,h1,hg]
  rfl

end Parameter

open IsRegularLocalRing RingTheory.Langlands.IsRegularLocalRing

variable [Algebra k R]

private lemma of_regular_quotient [Algebra k S] [PerfectField k]
    [EssFiniteType k R] [FormallySmooth k R]
    [IsRegularLocalRing R] [IsRegularLocalRing S]
    (f : R →ₐ[k] S) (hf : Surjective f) : FormallySmooth k S := by
  induction h : (maximalIdeal R).spanFinrank using Nat.strong_induction_on generalizing R with
  | h n ih =>
    rcases le_or_gt (ringKrullDim R) (ringKrullDim S) with hd|hd
    · have := isDomain R
      exact .of_equiv (.ofBijective f ⟨injective_of_dim_le _ hf hd, hf⟩)
    obtain ⟨x,hx,hx',hx0⟩ := exists_ker_param f.toRingHom hf hd
    let T := R ⧸ Ideal.span {x}
    have : IsRegularLocalRing T := (quotient hx hx').1
    have : EssFiniteType k (ResidueField R) := .comp k R _
    obtain ⟨L,hL⟩ := exists_functional_d k hx hx'
    have : FormallySmooth k T := .parameter k L hL
    have : EssFiniteType k T := .comp k R _
    have ht : (maximalIdeal T).spanFinrank < n := by
      rw [← h, ← not_le, spanFinrank_le_iff _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        Ideal.span_singleton_le_iff_mem]
      exact hx'
    have hker : Ideal.span {x} ≤ RingHom.ker f.toRingHom :=
      (Ideal.span_singleton_le_iff_mem _).mpr hx0
    refine ih _ ht (Ideal.Quotient.liftₐ _ f (fun _ ha => hker ha)) ?_ rfl
    exact Ideal.Quotient.lift_surjective_of_surjective _ _ hf

variable (k) in
lemma IsSmoothAt.of_regular [PerfectField k] [ht : FiniteType k R]
    (p : Ideal R) [p.IsPrime] [IsRegularLocalRing (Localization.AtPrime p)] :
    IsSmoothAt k p := by
  obtain ⟨ι,_,f,hf⟩ := FiniteType.iff_quotient_mvPolynomial'.mp ht
  let P := MvPolynomial ι k
  let q : Ideal P := p.comap f
  let T := Localization.AtPrime q
  have : FormallySmooth P T := .of_isLocalization q.primeCompl
  have : FormallySmooth k T := .comp k P T
  have : EssFiniteType k T := .comp k P T
  exact of_regular_quotient (Localization.localAlgHom q p f rfl)
    (RingHom.surjectiveOnStalks_of_surjective (f := f.toRingHom) hf p inferInstance)

variable (R S) in
lemma Etale.regular [IsRegularRing R] [Algebra R S] [Etale R S] : IsRegularRing S := by
  have := FiniteType.isNoetherianRing R S
  rw [isRegularRing_iff]
  intro q hq
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hdim : ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim (Localization.AtPrime q) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,
      IsLocalization.AtPrime.ringKrullDim_eq_height q, WithBot.coe_le_coe,
      Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
    exact le_self_add
  have eq := ((isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2
  rw [IsScalarTower.algebraMap_eq R (Localization.AtPrime p), ← Ideal.map_map,
    Localization.AtPrime.map_eq_maximalIdeal] at eq
  refine of_spanFinrank_maximalIdeal_le _ (le_trans ?_ hdim)
  rw [← eq, ← spanFinrank_maximalIdeal, Nat.cast_le]
  exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)

private lemma regular_of_localization [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (q : Ideal S) [q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime q)] :
    IsRegularLocalRing (Localization.AtPrime (q.under R)) := by
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime q) q
  exact of_ringEquiv (IsLocalization.algEquiv (q.comap (algebraMap R S)).primeCompl
    (Localization.AtPrime q) _).toRingEquiv

variable (R) in
lemma IsSmoothAt.regular [IsRegularRing R] [Algebra R S] [FiniteType R S]
    (p : Ideal S) [hp : p.IsPrime] [IsSmoothAt R p] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have := FinitePresentation.of_finiteType.mp (inferInstance : (FiniteType R S))
  obtain ⟨f,hf,n,_,_,_⟩ := IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := p)
  have := Etale.regular (MvPolynomial (Fin n) R) (Localization.Away f)
  have hd := (Ideal.disjoint_powers_iff_notMem f hp.isRadical).mpr hf
  have := IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.Away f) p hp hd
  -- Avoid dependent rewrites on `IsPrime` instance.
  suffices ∀ q : Ideal (Localization.Away f), ∀ [q.IsPrime],
      q.under S = p → IsRegularLocalRing (Localization.AtPrime p) from
    this _ (IsLocalization.under_map_of_isPrime_disjoint _ _ hp hd)
  rintro q hq rfl
  exact regular_of_localization (Submonoid.powers f) q

variable (R S) in
lemma Smooth.regular [IsRegularRing R] [Algebra R S] [Smooth R S] :
    IsRegularRing S := by
  have := FiniteType.isNoetherianRing R S
  exact ⟨fun p hp => IsSmoothAt.regular R p⟩

variable (k) in
lemma isSmoothAt_iff_regular [PerfectField k] [FiniteType k R] (p : Ideal R) [p.IsPrime] :
    IsSmoothAt k p ↔ IsRegularLocalRing (Localization.AtPrime p) :=
  ⟨fun _ => IsSmoothAt.regular k p, fun _ => IsSmoothAt.of_regular k p⟩

variable (k R) in
lemma smooth_iff_regular [PerfectField k] [FiniteType k R] : Smooth k R ↔ IsRegularRing R := by
  refine ⟨fun _ => Smooth.regular k R, fun _ => ?_⟩
  have := FinitePresentation.of_finiteType.mp (inferInstance : (FiniteType k R))
  suffices FormallySmooth k R from ⟨inferInstance,inferInstance⟩
  rw [← smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  exact fun p => IsSmoothAt.of_regular k p.asIdeal

end OAI.NumberTheory.Langlands.Algebra
