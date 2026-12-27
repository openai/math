module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Point
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Models
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

variable {k : Type} [Field k] {U : Scheme.{0}}

/-- A normal integral scheme with function field identified with k:
η hits the generic point with isomorphism on local rings. -/
structure NormalGeneric (η : Spec (.of k) ⟶ U) : Prop where
  integral : AlgebraicGeometry.IsIntegral U
  dominant : IsDominant η
  stalk : ∀ x, IsIso (η.stalkMap x)
  normal : ∀ x, IsIntegrallyClosed (U.presheaf.stalk x)

structure Model (η : Spec (.of k) ⟶ U) : Prop extends NormalGeneric η where
  ft : FiniteTypeZ U

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
