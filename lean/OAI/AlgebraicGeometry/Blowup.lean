module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import OAI.AlgebraicGeometry.Blowup.ReesAlgebra

/-!
# Blowup lifting and existence

We test lifts of dominant points with values in local domains. Such a lift exists
precisely when the extended ideal is principal.

* `Blowup.Charts` constructs the standard affine cover of the Rees blowup.
* `Blowup.AffineLift` proves the lifting criterion and properness over an affine base.
* `Blowup.Existence` uses `Blowup.Gluing` to construct a proper blowup of any nonzero
  ideal on an integral locally noetherian scheme.
* `Blowup.LocalRings` describes the local rings on the blowup inside a common field.
-/

@[expose] public section

universe u

open OAI.AlgebraicGeometry.Blowup

namespace OAI.AlgebraicGeometry
open _root_.AlgebraicGeometry CategoryTheory

/-- A morphism is a blowup if over each nonempty affine open it is isomorphic
to the Proj of the Rees algebra of the restricted ideal. For an integral base
and nonzero ideal these identifications agree on overlaps by density of the
complement of the center. -/
def IsBlowup {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop :=
  ∀ (U : X.affineOpens), (U.val : Set X).Nonempty →
    ∃ g : affineBlowup (I.ideal U) ⟶ Y,
      IsPullback g (affineBlowupToSpec (I.ideal U)) f (IsAffineOpen.fromSpec U.property)

namespace Blowup

/-- There is a lift iff `P` holds, with at most one lift. -/
structure UniqueLiftWhen {X Y T : Scheme.{u}} (f : Y ⟶ X) (g : T ⟶ X) (P : Prop) : Prop where
  exists_iff : (∃ l : T ⟶ Y, l ≫ f = g) ↔ P
  unique : ∀ {l l' : T ⟶ Y}, l ≫ f = g → l' ≫ f = g → l = l'

/-- Lift criterion over an affine base. -/
def AffineLiftCriterion {A : Type u} [CommRing A] (I : Ideal A) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of A)) : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (g : A →+* R), Function.Injective g →
    UniqueLiftWhen f (Spec.map (CommRingCat.ofHom g)) (I.map g).IsPrincipal

/-- Lift criterion tested via each nonempty affine open. -/
def LocalLiftCriterion {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop :=
  ∀ (U : X.affineOpens), (U.val : Set X).Nonempty →
    ∀ {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
      (g : Γ(X, U) →+* R), Function.Injective g →
      UniqueLiftWhen f (Spec.map (CommRingCat.ofHom g) ≫ IsAffineOpen.fromSpec U.property)
        ((I.ideal U).map g).IsPrincipal

/-- A proper integral model of the Rees blowup. It has the local lifting
property and restricts to an isomorphism over the dense complement of the center. -/
structure IsProperModel {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop where
  isBlowup : IsBlowup I f
  localLiftCriterion : LocalLiftCriterion I f
  integral : IsIntegral Y
  dominant : IsDominant f
  proper : IsProper f
  dense : Dense (I.support.compl : Set X)
  dense_preimage : Dense ((f ⁻¹ᵁ I.support.compl) : Set Y)
  iso : IsIso (f ∣_ I.support.compl)

end Blowup

end OAI.AlgebraicGeometry
