module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.OnePole.OnePole
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# A valuation finite over an affine disk

In a function field (`FF K L`) of characteristic zero, any nontrivial
place is actually the inverse image set-theoretically of 0 under a suitable
finite map to the projective line. See `exists_finite`, expressed on the
local rings; uses the one-pole lemma and the valuation criterion of integrality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace OnePole

open Polynomial IsLocalRing
open scoped nonZeroDivisors

variable (K : Type) [Field K]

def origin : Ideal K[X] := RingHom.ker constantCoeff

instance : (origin K).IsPrime := RingHom.ker_isPrime _

abbrev Disk := Localization.AtPrime (origin K)

def t : Disk K := algebraMap K[X] (Disk K) X

instance : IsDiscreteValuationRing (Disk K) := by
  apply IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    K[X] (P := origin K)
  intro h
  have : X ∈ origin K := by change (X : K[X]).coeff 0 = 0; simp
  rw [h] at this
  exact X_ne_zero this

lemma maximal_eq : maximalIdeal (Disk K) = Ideal.span {t K} := by
  have h : origin K = Ideal.span {X} := by
    ext p
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    rfl
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (origin K)]
  refine (congrArg (Ideal.map _) h).trans ?_
  rw [Ideal.map_span, Set.image_singleton]
  rfl

lemma irr_t : Irreducible (t K) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (maximal_eq _)

variable {K} {A : Type} [CommRing A]

lemma exists_eval (i : K →+* A) (z : A) (hz : ∀ m : Ideal A, m.IsMaximal → z ∈ m) :
    ∃ f : Disk K →+* A, f.comp (algebraMap K (Disk K)) = i ∧ f (t K) = z := by
  let e := eval₂RingHom i z
  have h (p : (origin K).primeCompl) : IsUnit (e p.val) := by
    by_contra he
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp he)
    have hp := hle (Ideal.mem_span_singleton_self _)
    rw [← p.val.divX_mul_X_add, map_add, map_mul,
      show e X = z from eval₂_X _ _,
      show e (C (p.val.coeff 0)) = i _ from eval₂_C _ _] at hp
    have ne : p.val.coeff 0 ≠ 0 := p.property
    rw [m.add_mem_iff_right (Ideal.mul_mem_left _ _ (hz m hm))] at hp
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hp ((isUnit_iff_ne_zero.mpr ne).map i))
  refine ⟨IsLocalization.lift h, RingHom.ext fun a => ?_, (IsLocalization.lift_eq h X).trans (eval₂_X _ _)⟩
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K K[X], IsLocalization.lift_eq]
  exact eval₂_C _ _

lemma exists_eval_local [IsLocalRing A] (i : K →+* A) (z : A) (hz : z ∈ maximalIdeal A) :
    ∃ f : Disk K →+* A, f.comp (algebraMap K (Disk K)) = i ∧ f (t K) = z :=
  exists_eval i z fun _ hm => (eq_maximalIdeal hm).symm ▸ hz

lemma disk_ext {f g : Disk K →+* A}
    (h : f.comp (algebraMap K _) = g.comp (algebraMap K _))
    (e : f (t K) = g (t K)) : f = g := by
  apply IsLocalization.ringHom_ext (origin K).primeCompl
  refine Polynomial.ringHom_ext (fun a => ?_) e
  have := RingHom.congr_fun h a
  rwa [RingHom.comp_apply, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply K K[X]] at this

lemma regular {f : Disk K →+* A} (h : IsRegular (f (t K))) {a : Disk K}
    (ha : a ≠ 0) : IsRegular (f a) := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha (irr_t K)
  rw [map_mul, map_pow]
  exact (u.isUnit.map f).isRegular.mul (h.pow n)

lemma injective [IsDomain A] {f : Disk K →+* A} (h : f (t K) ≠ 0) :
    Function.Injective f := (injective_iff_map_eq_zero f).mpr fun a ha => by
  by_contra hn
  exact (regular (isRegular_iff_ne_zero.mpr h) hn).ne_zero ha

section F

/-- Function field. -/
structure FF (K L : Type) [Field K] [Field L] [Algebra K L] : Prop where
  eft : Algebra.EssFiniteType K L
  trdeg : Algebra.trdeg K L = 1

variable (K) (F : Type) [Field F] [Algebra K F] {L : Type} [Field L] [Algebra K L]

lemma FF.frac [Algebra (Polynomial K) F] [IsScalarTower K (Polynomial K) F]
    [IsFractionRing (Polynomial K) F] : FF K F := by
  have : Algebra.EssFiniteType K[X] F := .of_isLocalization F K[X]⁰
  have : Algebra.IsAlgebraic K[X] F :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff _ F _).mpr (Algebra.IsAlgebraic.isAlgebraic _)⟩
  refine ⟨.comp _ K[X] _, ?_⟩
  rw [← trdeg_add_eq K K[X], Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]

variable [Algebra F L] [IsScalarTower K F L]

lemma FF.finite (h : FF K L) (h' : FF K F) : Module.Finite F L := by
  have := h.eft
  have : Algebra.EssFiniteType F L := .of_comp K F L
  have hdeg : Algebra.trdeg F L = 0 := by
    by_contra ne
    have : 1 + 1 ≤ (1 : Cardinal.{0}) := calc
      1 + 1 ≤ Algebra.trdeg K F + Algebra.trdeg F L :=
        add_le_add h'.trdeg.ge (Cardinal.one_le_iff_ne_zero.mpr ne)
      _ = _ := (trdeg_add_eq K F).trans h.trdeg
    exact (by norm_num : ¬ 1 + 1 ≤ (1 : Cardinal.{0})) this
  have := trdeg_eq_zero_iff.mp hdeg
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

lemma FF.of_finite [Module.Finite F L] (h : FF K F) : FF K L := by
  have := h.eft
  refine ⟨.comp K F L, ?_⟩
  rw [← trdeg_add_eq K F, h.trdeg, trdeg_eq_zero, add_zero]

end F

abbrev RatF (K : Type) [Field K] := FractionRing (Polynomial K)

instance : IsScalarTower K (Disk K) (RatF K) := .to₁₃₄ _ K[X] _ _

variable (K) {L : Type} [Field L] [Algebra K L]

private lemma ff_ext (R : Type) [CommRing R] [Algebra K R] [Algebra R (RatF K)]
    [IsScalarTower K R (RatF K)] [IsFractionRing R (RatF K)]
    [Algebra R L] [IsScalarTower K R L]
    (hf : FF K L) (hi : Function.Injective (algebraMap R L)) :
    ∃ _ : Algebra (RatF K) L, IsScalarTower R (RatF K) L ∧ Module.Finite (RatF K) L := by
  let := (IsFractionRing.lift (K := RatF K) hi).toAlgebra
  have tower : IsScalarTower R (RatF K) L :=
    .of_algebraMap_eq (fun _ => (IsFractionRing.lift_algebraMap hi _).symm)
  have : IsScalarTower K (RatF K) L := .to₁₃₄ _ R _ _
  exact ⟨_, tower, FF.finite K _ hf (.frac ..)⟩

private lemma via_inv (O : ValuationSubring L)
    (ho : ∀ a, algebraMap K L a ∈ O) (c : L) (hc : c ∉ O) :
    ∃ _ : Algebra (Disk K) L,
      IsScalarTower K (Disk K) L ∧
      Function.Injective (algebraMap (Disk K) L) ∧
      (∀ r, algebraMap (Disk K) L r ∈ O) ∧
      O.valuation (algebraMap (Disk K) L (t K)) < 1 ∧
      algebraMap (Disk K) L (t K) = c⁻¹ := by
  have ne : c⁻¹ ≠ 0 := inv_ne_zero (fun h => hc (h ▸ zero_mem _))
  rw [← O.valuation_le_one_iff, not_le] at hc
  have h : O.valuation c⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc
  let z : O := ⟨c⁻¹, (O.valuation_le_one_iff _).mp h.le⟩
  let i := (algebraMap K L).codRestrict O ho
  obtain ⟨f, hf, he⟩ := exists_eval_local i z ((O.valuation_lt_one_iff z).mpr h)
  let := (O.subtype.comp f).toAlgebra
  have e : algebraMap (Disk K) L (t K) = c⁻¹ := congrArg Subtype.val he
  exact ⟨_, .of_algebraMap_eq (fun a => congrArg Subtype.val (RingHom.congr_fun hf a).symm),
    injective (e ▸ ne), fun r => (f r).property, e ▸ h, e⟩

variable [CharZero K]

private lemma first_pole (hf : FF K L) (O : ValuationSubring L)
    (ho : ∀ a, algebraMap K L a ∈ O) (hne : O ≠ ⊤) :
    ∃ c ∉ O, ∀ V : ValuationSubring L, (∀ a, algebraMap K L a ∈ V) → c ∉ V → O ≤ V := by
  obtain ⟨x, hx⟩ : ∃ x : L, x ∉ O := by
    by_contra! h; exact hne (top_unique fun x _ => h x)
  obtain ⟨_, tower, inj, _, lt, _⟩ := via_inv K O ho x hx
  let := ((algebraMap (Disk K) L).comp (algebraMap K[X] (Disk K))).toAlgebra
  have : IsScalarTower K[X] (Disk K) L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K K[X] L := .to₁₂₄ K K[X] (Disk K) L
  obtain ⟨_, _, _⟩ := ff_ext K K[X] hf (inj.comp
    (IsLocalization.injective _ (origin K).primeCompl_le_nonZeroDivisors))
  have : Module.Finite K[X] (integralClosure K[X] L) := IsIntegralClosure.finite _ (RatF K) L _
  have : IsDedekindDomain (integralClosure K[X] L) := IsIntegralClosure.isDedekindDomain K[X] (RatF K) L _
  have : IsFractionRing (integralClosure K[X] L) L :=
    integralClosure.isFractionRing_of_finite_extension (RatF K) L
  exact exists_pole_core O ho lt
    (show algebraMap (Disk K) L (t K) ≠ 0 from (map_ne_zero_iff _ inj).mpr (irr_t K).ne_zero)

omit [CharZero K] [Algebra K L] in
private lemma full [Algebra (Disk K) L] [Algebra (RatF K) L]
    [IsScalarTower (Disk K) (RatF K) L] [Module.Finite (RatF K) L]
    (V : ValuationSubring L) (h : ∀ r, algebraMap (Disk K) L r ∈ V)
    {c : L} (hc : c ∈ V) (he : c * algebraMap (Disk K) L (t K) = 1) (x : L) : x ∈ V := by
  let i := (algebraMap (Disk K) L).codRestrict V h
  have hu : IsUnit (i (t K)) := .of_mul_eq_one (⟨c, hc⟩ : V) (by rw [mul_comm]; exact Subtype.ext he)
  apply integral_mem V _ (Algebra.IsIntegral.isIntegral (R := RatF K) x)
  intro a
  obtain ⟨⟨b, ⟨d, hd⟩⟩, e⟩ := IsLocalization.surj (Disk K)⁰ a
  have du : IsUnit (i d) := by
    obtain ⟨n, u, ed⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero hd) (irr_t K)
    rw [ed, map_mul, map_pow]; exact (u.isUnit.map i).mul (hu.pow _)
  obtain ⟨u, uu⟩ := du.exists_right_inv
  have ed : algebraMap (Disk K) L d * u.val = 1 := congrArg Subtype.val uu
  rw [← mul_one (algebraMap (RatF K) L a), ← ed, ← mul_assoc,
    IsScalarTower.algebraMap_apply (Disk K) (RatF K), ← map_mul, e,
    ← IsScalarTower.algebraMap_apply]
  exact mul_mem (h _) u.property

lemma exists_finite (hf : FF K L) (O : ValuationSubring L)
    (ho : ∀ a, algebraMap K L a ∈ O) (hne : O ≠ ⊤) :
    IsDiscreteValuationRing O ∧
    ∃ f : Disk K →+* O, f.comp (algebraMap K _) = (algebraMap K L).codRestrict O ho ∧
      f.Finite ∧ f (t K) ≠ 0 ∧ f (t K) ∈ maximalIdeal O := by
  obtain ⟨c, hc, sep⟩ := first_pole K hf O ho hne
  obtain ⟨_, _, hi, hm, hs, he⟩ := via_inv K O ho c hc
  obtain ⟨_, _, _⟩ := ff_ext K (Disk K) hf hi
  have cent (V : ValuationSubring L) (hv : ∀ r, algebraMap (Disk K) L r ∈ V) : O ≤ V := by
    by_cases hc' : c ∈ V
    · have mm : c * algebraMap (Disk K) L (t K) = 1 := by
        rw [he, mul_inv_cancel₀ (fun (h : c = 0) => hc (h ▸ zero_mem _))]
      exact fun _ _ => full K V hv hc' mm _
    apply sep V _ hc'
    intro a
    rw [IsScalarTower.algebraMap_apply K (Disk K)]
    exact hv _
  have : IsIntegralClosure O (Disk K) L := by
    refine ⟨O.subtype_injective, fun {x} => ⟨fun hx => ⟨⟨x, integral_mem O hm hx⟩, rfl⟩, ?_⟩⟩
    rintro ⟨x, rfl⟩
    change x.val ∈ (integralClosure (Disk K) L).toSubring
    by_contra hx
    obtain ⟨V, hV, hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
    exact hx (cent V (fun _ => hV isIntegral_algebraMap) x.property)
  let f := (algebraMap (Disk K) L).codRestrict O hm
  let := f.toAlgebra
  have : IsScalarTower (Disk K) (↥O) L := .of_algebraMap_eq fun _ => rfl
  have fin : Module.Finite (Disk K) (↥O) := IsIntegralClosure.finite _ (RatF K) L _
  have hn : f (t K) ≠ 0 := fun h => (map_ne_zero_iff _ hi).mpr (irr_t K).ne_zero (congrArg Subtype.val h)
  have hs : f (t K) ∈ maximalIdeal O := (O.valuation_lt_one_iff _).mpr hs
  have : IsNoetherianRing O := IsNoetherianRing.of_finite (Disk K) _
  have nf : ¬ IsField O := by
    rw [isField_iff_maximalIdeal_eq]
    intro h; rw [h] at hs; exact hn hs
  exact ⟨((IsDiscreteValuationRing.TFAE O nf).out 1 2).mpr (inferInstance : ValuationRing O), f,
    RingHom.ext fun a => Subtype.ext (IsScalarTower.algebraMap_apply K (Disk K) L a).symm,
    fin, hn, hs⟩

end OnePole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
