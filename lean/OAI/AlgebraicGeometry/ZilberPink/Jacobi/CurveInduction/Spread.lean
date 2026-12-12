module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Pencil
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.RET.Spread
import OAI.NumberTheory.Transcendence.Geo.QC.SpreadBasis

/-!
# Spreading finite étale and freeness
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence
open scoped TensorProduct

section Scheme

open CategoryTheory _root_.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
open SFT

set_option backward.isDefEq.respectTransparency false in
lemma fe_scheme [Algebra.FiniteType R A] (T : Type) [CommRing T] [Algebra R T] :
    let f := ((aff R A).baseChange (Sp.map (algebraMap R T))).π
    IsFinite f ∧ Etale f ↔ FE R A T := by
  dsimp only
  let e := ((aff R A).cart _).iso (affCart R T A)
  rw [← e.hom.over, MorphismProperty.cancel_left_of_respectsIso @IsFinite,
    MorphismProperty.cancel_left_of_respectsIso @Etale]
  exact and_congr ((IsFinite.SpecMap_iff _).trans RingHom.finite_algebraMap)
    (HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap)

public lemma FE.shrink [Algebra.FinitePresentation R A] (D : Submonoid R)
    (T : Type) [CommRing T] [Algebra R T] [IsLocalization D T] (h : FE R A T) :
    ∃ d ∈ D, FE R A (Localization.Away d) := by
  have : LocallyOfFinitePresentation (aff R A).π :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  obtain ⟨hf,he⟩ := (fe_scheme T).mpr h
  obtain ⟨d, hd, h⟩ := Spread.shrink_finite_etale D T (aff R A) IsFP.mk hf he
  exact ⟨d, hd, (fe_scheme _).mp h⟩

end Scheme

open Algebra
variable {R S A B T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing T]

section

variable [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra R A]

public lemma FE.tower (h : FE R A S) : FE R A T := by
  obtain ⟨hf,he⟩ := h
  let e := Algebra.TensorProduct.cancelBaseChange R S T T A
  exact ⟨.equiv e.toLinearEquiv, .of_equiv e⟩

variable [Algebra R B] [Algebra S B] [Algebra A B] [IsScalarTower R S B]
  [IsScalarTower R A B] [IsPushout R S A B]

public lemma FE.pushback (h : FE S B T) : FE R A T := by
  obtain ⟨hf,he⟩ := h
  let e := (Algebra.TensorProduct.congr .refl (IsPushout.equiv R S A B).symm).trans
    (Algebra.TensorProduct.cancelBaseChange R S T T A)
  exact ⟨.equiv e.toLinearEquiv, .of_equiv e⟩

end

public lemma FE.unit [Algebra R A] [Algebra R T] {d : R} (h : FE R A (Localization.Away d))
    (u : IsUnit (algebraMap R T d)) : FE R A T := by
  let := (IsLocalization.Away.lift (S := Localization.Away d) d u).toAlgebra
  have : IsScalarTower R (Localization.Away d) T :=
    .of_algebraMap_eq fun _ => (IsLocalization.Away.lift_eq d u _).symm
  exact h.tower

@[expose] public def SoundAt (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (d : R) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T], IsUnit (algebraMap R T d) →
    FE R A T ∧ Module.Free T (T ⊗[R] A)

public lemma SoundAt.of_pushout [Algebra R T] [Algebra R A] [Algebra T B] [Algebra A B]
    [Algebra R B] [IsScalarTower R T B] [IsScalarTower R A B] [IsPushout R T A B]
    {d : R} (h : SoundAt R A d) (u : IsUnit (algebraMap R T d)) :
    Etale T B ∧ Module.Finite T B ∧ Module.Free T B := by
  obtain ⟨⟨hf, he⟩, hh⟩ := h T u
  let e := IsPushout.equiv R T A B
  exact ⟨.of_equiv e, .equiv e.toLinearEquiv, .of_equiv e.toLinearEquiv⟩

lemma affine_free (S B : Type) [CommRing S] [CommRing B] [IsNoetherianRing S] [Algebra S B]
    [Module.Finite S B] [Etale S B] (p : Ideal S) [p.IsPrime] :
    ∃ s ∉ p, SoundAt S B s := by
  let K := Localization.AtPrime p
  have : Module.Free K (K ⊗[S] B) := Module.free_of_flat_of_isLocalRing
  have h : Localizes (algebraMap S K) p.primeCompl := by
    unfold Localizes; rw [toAlgebra_algebraMap]; infer_instance
  have := Module.finitePresentation_of_finite S B
  obtain ⟨s,hs,h⟩ := (IsBC.tensor S K B).spread_free h
  exact ⟨s, hs, fun T _ _ u => ⟨⟨inferInstance, inferInstance⟩, h _ u _ (IsBC.tensor S T B)⟩⟩

attribute [local instance] RingHom.ker_isPrime in
public lemma sound_for_prime [IsNoetherianRing R] [Algebra R A] [Algebra.FinitePresentation R A]
    {k : Type} [Field k] (x : R →+* k)
    (h : FE R A (Localization.AtPrime (RingHom.ker x))) :
    ∃ d : R, x d ≠ 0 ∧ SoundAt R A d := by
  obtain ⟨d, hd, hf, he⟩ := FE.shrink (RingHom.ker x).primeCompl _ h
  let S := Localization.Away d
  have : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers d) S inferInstance
  have ne : x d ≠ 0 := hd
  let y : S →+* k := IsLocalization.Away.lift d ne.isUnit
  obtain ⟨s,hs,hsound⟩ := affine_free S (S ⊗[R] A) (RingHom.ker y)
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj d s
  have e (r) : y (algebraMap R S r) = x r := IsLocalization.Away.lift_eq d _ _
  refine ⟨d*a, ?_, fun T _ _ u => ?_⟩
  · rw [map_mul, ← e a, ← ha, map_mul, map_pow, e]
    exact mul_ne_zero ne (mul_ne_zero hs (pow_ne_zero _ ne))
  · rw [map_mul, IsUnit.mul_iff] at u
    let := (IsLocalization.Away.lift (S := S) d u.1).toAlgebra
    have : IsScalarTower R S T :=
      .of_algebraMap_eq fun _ => (IsLocalization.Away.lift_eq d u.1 _).symm
    have us : IsUnit (algebraMap S T s) := by
      have := u.2
      rw [IsScalarTower.algebraMap_apply R S T, ← ha, map_mul, IsUnit.mul_iff] at this
      exact this.1
    obtain ⟨-, hb⟩ := hsound T us
    exact ⟨FE.tower (S := S) ⟨hf,he⟩,
      .of_equiv (Algebra.TensorProduct.cancelBaseChange R S T T A).toLinearEquiv⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
