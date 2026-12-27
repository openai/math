module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
public import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.Field

/-!
# Ground rings for the trace induction

Finite type domains over the integers in characteristic zero, smooth
over the rationals after tensoring with the rationals.

We will pass to a polynomial ring in one variable and apply induction.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped nonZeroDivisors TensorProduct

namespace BSD.Weight.Spread

abbrev denoms (A : Type) [CommRing A] := Algebra.algebraMapSubmonoid A ℤ⁰

class Ground (A : Type) [CommRing A] : Prop where
  dom : IsDomain A
  char : CharZero A
  ft : Algebra.FiniteType ℤ A
  rat : ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R)
    (_ : IsLocalization (denoms A) R) (i : ℚ →+* R), i.Smooth

attribute [scoped instance low] Ground.dom Ground.char Ground.ft

namespace Ground

variable {A B : Type} [CommRing A] [CommRing B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem of_smooth [Ground A] [IsDomain B] [Algebra A B] [Algebra.Smooth A B]
    (hi : Function.Injective (algebraMap A B)) : Ground B where
  dom := inferInstance
  char := charZero_of_injective_algebraMap hi
  ft := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  rat := by
    obtain ⟨R,_,_,_,i,hs⟩ := Ground.rat (A := A)
    refine ⟨R ⊗[A] B,inferInstance,inferInstance,?_,(algebraMap R _).comp i,
      hs.comp (RingHom.smooth_algebraMap.mpr inferInstance)⟩
    have hd : denoms B = Algebra.algebraMapSubmonoid B (denoms A) := by
      unfold denoms
      rw [Algebra.algebraMapSubmonoid_map_map]
    rw [hd]
    infer_instance

instance [Ground A] : Ground (Polynomial A) :=
  have : Algebra.Smooth A (Polynomial A) := {}
  of_smooth (A := A) Polynomial.C_injective

theorem away [Ground A] {x : A} (hx : x ≠ 0) : Ground (Localization.Away x) := by
  have hn := powers_le_nonZeroDivisors_of_noZeroDivisors hx
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away x) hn
  exact of_smooth (IsLocalization.injective _ hn)

theorem unit_denoms {F : Type} [Field F] [CharZero F] (i : A →+* F)
    (x : denoms A) : IsUnit (i x) := by
  obtain ⟨-, z, hz, rfl⟩ := x
  change IsUnit (i z)
  rw [map_intCast]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz))

attribute [local instance high] Fr.kalg in
private theorem rat_smooth {R : Type} [CommRing R] [Algebra A R]
    [IsLocalization (denoms A) R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
    (i : A →+* K) (hi : Function.Injective i) : Algebra.Smooth ℚ R := by
  let j : R →+* K := IsLocalization.lift (unit_denoms i)
  have hj : Function.Injective j := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun e => by simpa [j] using congrArg j e, fun e => congrArg _ (hi e)⟩
  have := hj.isDomain j
  have := Algebra.IsAlgebraic.of_injective j.toRatAlgHom hj
  let := (isField_of_isIntegral_of_isField' (S := R) (Field.toIsField ℚ)).toField
  exact { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem of_inj [Algebra.FiniteType ℤ A] (i : A →+* K) (hi : Function.Injective i) :
    Ground A where
  dom := hi.isDomain i
  char := i.charZero
  ft := inferInstance
  rat := ⟨ℚ ⊗[ℤ] A, inferInstance, inferInstance, inferInstance, algebraMap _ _,
    RingHom.smooth_algebraMap.mpr (rat_smooth i hi)⟩

end Ground

scoped instance (priority := low) ground_noeth (A : Type) [CommRing A] [Ground A] : IsNoetherianRing A :=
  Algebra.FiniteType.isNoetherianRing ℤ A

end BSD.Weight.Spread

end OAI.NumberTheory.BirchSwinnertonDyer
