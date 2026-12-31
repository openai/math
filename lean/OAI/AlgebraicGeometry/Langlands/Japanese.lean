module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.PurelyInseparable.Exponent

/-!
# Finite integral closure

For a finite extension of the fraction field of a normal Noetherian
domain which is F-finite or of characteristic zero.
-/

public section

open Function

namespace OAI.AlgebraicGeometry.Langlands.Japanese

/-- Descent along an injective postcomposition. -/
lemma finite_pre {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsNoetherianRing R] (f : R →+* S) (g : S →+* T) (h : (g.comp f).Finite)
    (hg : Injective g) : f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  have : Module.Finite R T := h
  let e : S →ₐ[R] T := { g with commutes' := fun _ => rfl }
  exact Module.Finite.of_injective e.toLinearMap hg

lemma finite_iterate (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p]
    (h : (frobenius R p).Finite) (n : ℕ) : (iterateFrobenius R p n).Finite := by
  induction n with
  | zero => rw [iterateFrobenius_zero]; exact RingHom.Finite.id _
  | succ n ih => rw [iterateFrobenius_add, iterateFrobenius_one]; exact ih.comp h

section

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]

include K in
lemma finite (p : ℕ) [ExpChar A p] (h : (frobenius A p).Finite) :
    Module.Finite A (integralClosure A L) := by
  let F := separableClosure K L
  let n := IsPurelyInseparable.exponent F L
  have : ExpChar K p := expChar_of_injective_ringHom (IsFractionRing.injective A K) p
  have : ExpChar L p := expChar_of_injective_ringHom (algebraMap K L).injective p
  have : ExpChar F p := expChar_of_injective_ringHom (algebraMap K F).injective p
  have hF (x : L) : iterateFrobenius L p n x ∈ F := by
    have hx := IsPurelyInseparable.exponent_def F x
    rw [ringExpChar.eq F p] at hx
    obtain ⟨y, hy⟩ := hx
    change algebraMap F L y = iterateFrobenius L p n x at hy
    rw [← hy]; exact y.property
  have : IsScalarTower A F L := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K F]; rfl
  have hf := RingHom.finite_algebraMap.mpr
    (IsIntegralClosure.finite A K F (integralClosure A F))
  let g₁ : integralClosure A L →+* F :=
    ((iterateFrobenius L p n).comp (integralClosure A L).val.toRingHom).codRestrict F
      fun x => hF x
  let g := g₁.codRestrict (integralClosure A F) fun x => by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F L) (algebraMap F L).injective).mp
    exact (show IsIntegral A (x : L) from x.property).pow _
  rw [← RingHom.finite_algebraMap]
  refine finite_pre _ g ?_ ?_
  · convert hf.comp (finite_iterate A p h n) using 1
    ext a
    change (algebraMap A L a) ^ _ = algebraMap F L (algebraMap A F (a ^ _))
    rw [← map_pow, ← IsScalarTower.algebraMap_apply]
  · intro x y hxy
    apply Subtype.ext
    apply (iterateFrobenius L p n).injective
    exact congrArg (fun z : integralClosure A F => ((z : F) : L)) hxy

end

attribute [local instance] FractionRing.liftAlgebra

/-- Integral closure is finite, also normalizing a finite extension of the original ring. -/
lemma finite_of_finite
    (A B L : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra A B] [FaithfulSMul A B]
    [Module.Finite A B]
    [Field L] [Algebra B L] [Algebra (FractionRing B) L]
    [IsScalarTower B (FractionRing B) L] [Module.Finite (FractionRing B) L]
    (p : ℕ) [ExpChar A p] (h : (frobenius A p).Finite) :
    Module.Finite B (integralClosure B L) := by
  let := Algebra.compHom L (algebraMap A B)
  have : IsScalarTower A B L := .of_algebraMap_eq fun _ => rfl
  let := Algebra.compHom L (algebraMap (FractionRing A) (FractionRing B))
  have : IsScalarTower (FractionRing A) (FractionRing B) L :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (FractionRing A) L := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply B (FractionRing B) L,
      IsScalarTower.algebraMap_apply (FractionRing A) (FractionRing B) L,
      ← IsScalarTower.algebraMap_apply A B, ← IsScalarTower.algebraMap_apply A (FractionRing A)]
  have : Module.Finite (FractionRing A) L := Module.Finite.trans (FractionRing B) L
  have hf := finite A (FractionRing A) L p h
  have hEq : (integralClosure B L).restrictScalars A = integralClosure A L := by
    ext
    exact ⟨fun h => isIntegral_trans (A := B) _ h,
      fun h => (show IsIntegral A _ from h).tower_top⟩
  rw [← hEq] at hf
  have : Module.Finite A (integralClosure B L) := hf
  exact .of_restrictScalars_finite A _ _

end OAI.AlgebraicGeometry.Langlands.Japanese

