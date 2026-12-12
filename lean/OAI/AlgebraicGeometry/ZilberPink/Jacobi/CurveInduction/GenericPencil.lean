module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Spread
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The pencil over a generic base and spreading
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open Algebra Polynomial
open scoped TensorProduct nonZeroDivisors

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

section

variable [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra S B] [IsScalarTower R S B] [IsPushout R S A B]

attribute [local instance] RingHom.ker_isPrime

lemma FE.prime {M : Submonoid R} [IsLocalization M S] {k : Type} [Field k]
    (x : S →+* k) {s : S} (hs : x s ≠ 0) (h : FE S B (Localization.Away s)) :
    FE R A (Localization.AtPrime (RingHom.ker (x.comp (algebraMap R S)))) := by
  let y := x.comp (algebraMap R S)
  let T := Localization.AtPrime (RingHom.ker y)
  have hu (r : R) (hr : y r ≠ 0) : IsUnit (algebraMap R T r) :=
    IsLocalization.map_units T (⟨r,hr⟩ : (RingHom.ker y).primeCompl)
  let := (IsLocalization.lift (S := S)
    (fun m : M => hu m (((IsLocalization.map_units S m).map x).ne_zero))).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun _ => (IsLocalization.lift_eq _ _).symm
  obtain ⟨⟨r,m⟩,e⟩ := IsLocalization.surj M s
  have hr := hu r (by
    change x _ ≠ 0
    rw [← e, map_mul]
    exact mul_ne_zero hs ((IsLocalization.map_units S m).map x).ne_zero)
  rw [IsScalarTower.algebraMap_apply R S T, ← e, map_mul, IsUnit.mul_iff] at hr
  exact FE.pushback (h.unit hr.1)

end

attribute [local instance] Polynomial.algebra

section

variable (R) [Algebra R A] [IsNoetherianRing R] [Algebra.FiniteType R A]

variable (k : Type) [Field k] [Algebra R k] [IsFractionRing R k]

variable (B) [Algebra A B] [Algebra R B] [IsScalarTower R A B]
  [Algebra k B] [IsScalarTower R k B] [IsPushout R A k B]

lemma diagram (q : A) :
    letI := (aeval (R := R) q).toRingHom.toAlgebra
    letI := (aeval (R := k) (algebraMap A B q)).toRingHom.toAlgebra
    (Etale R[X] A → Etale k[X] B) ∧
    (∀ f : k[X], f.eval 0 ≠ 0 → FE k[X] B (Localization.Away f) →
      ∃ d : R[X], d.eval 0 ≠ 0 ∧ SoundAt R[X] A d) := by
  let := (aeval (R := R) q).toRingHom.toAlgebra
  let := (aeval (R := k) (algebraMap A B q)).toRingHom.toAlgebra
  let := (aeval (R := R) (algebraMap A B q)).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A := .of_algebraMap_eq fun x => ((aeval q).commutes x).symm
  have : IsScalarTower k k[X] B :=
    .of_algebraMap_eq fun x => ((aeval _).commutes x).symm
  have : IsScalarTower R[X] k[X] B :=
    .of_algebraMap_eq fun x => (aeval_map_algebraMap _ _ x).symm
  have : IsScalarTower R[X] A B :=
    .of_algebraMap_eq fun x => aeval_algHom_apply (IsScalarTower.toAlgHom R A B) q x
  have := IsScalarTower.to₁₃₄ R k k[X] B
  have : IsPushout R[X] k[X] A B :=
    ((IsPushout.comp_iff R R[X] k k[X]).mp (inferInstance : IsPushout R A k B)).symm
  constructor
  · intro h
    have := ‹IsPushout R[X] k[X] A B›.symm
    exact RingHom.Etale.isStableUnderBaseChange R[X] _ _ _ (RingHom.etale_algebraMap.mpr h)
  · intro f hn hf
    have := Algebra.FiniteType.of_restrictScalars_finiteType R R[X] A
    have : FinitePresentation R[X] A := FinitePresentation.of_finiteType.mp inferInstance
    have := Polynomial.isLocalization R⁰ k
    obtain ⟨d,hd,h⟩ := sound_for_prime _
      (hf.prime (R := R[X]) (A := A) (M := R⁰.map C) (evalRingHom 0) hn)
    refine ⟨d, fun h0 => hd ?_, h⟩
    change (d.map (algebraMap R k)).eval 0 = 0
    rw [← map_zero (algebraMap R k), eval_map_apply, h0]

include B k in
lemma bend_aux [CharZero k] (t : A) (h : (aeval (R := R) t).toRingHom.Etale) :
    ∃ b : A, ∃ d : R[X], d.eval 0 ≠ 0 ∧
      letI := (aeval (R := R) (t * (1 + t * b))).toRingHom.toAlgebra
      SoundAt R[X] A d := by
  have clear (a : B) : ∃ c : k, c ≠ 0 ∧ c • a ∈ (algebraMap A B).range := by
    have := (Algebra.isLocalization_iff_isPushout R⁰ k).mpr (inferInstance : IsPushout R A k B)
    obtain ⟨⟨x,_,c,hc,rfl⟩,he⟩ := IsLocalization.surj (algebraMapSubmonoid A R⁰) a
    refine ⟨algebraMap R k c, (IsLocalization.map_units k (⟨_,hc⟩ : R⁰)).ne_zero, x, ?_⟩
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R A B,
      mul_comm]
    exact he.symm
  obtain ⟨_,⟨b,rfl⟩,f,hn,hf⟩ := find_pencil k (algebraMap A B t) (algebraMap A B).range
    ((diagram R B k t).1 h) ⟨t,rfl⟩ clear
  refine ⟨b,(diagram R B k _).2 f hn ?_⟩
  rw [map_mul,map_add,map_one,map_mul]
  exact hf

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
public lemma bend [IsDomain R] [CharZero R] (t : A) (h : (aeval (R := R) t).toRingHom.Etale) :
    ∃ b : A, ∃ d : R[X], d.eval 0 ≠ 0 ∧
      letI := (aeval (R := R) (t * (1 + t * b))).toRingHom.toAlgebra
      SoundAt R[X] A d := by
  exact bend_aux R (A ⊗[R] FractionRing R) (FractionRing R) t h

end
public lemma SoundAt.advance [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    {d : R} (h : SoundAt R A d) (surj : Function.Surjective (algebraMap R S)) :
    SoundAt S A (algebraMap R S d) := by
  intro T _ _ u
  let := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun _ => rfl
  have : TensorProduct.CompatibleSMul R S T A := .of_algebraMap_surjective _ _ surj
  let e := (Algebra.TensorProduct.equivOfCompatibleSMul R S T T A).symm
  obtain ⟨⟨hf,he⟩,hb⟩ := h T u
  exact ⟨⟨.equiv e.toLinearEquiv, .of_equiv e⟩, .of_equiv e.toLinearEquiv⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
