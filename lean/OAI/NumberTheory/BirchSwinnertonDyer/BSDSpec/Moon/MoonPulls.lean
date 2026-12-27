module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Two base change predicates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

variable {X Y S T U : Scheme.{0}}

/-- f is the base change of g along η (up to isomorphism). -/
def Pulls (f : X ⟶ S) (η : S ⟶ U) (g : Y ⟶ U) : Prop :=
  ∃ i, IsPullback i f g η

/-- f and g become isomorphic when pulled back to U. -/
def SamePull (f : X ⟶ S) (a : U ⟶ S) (g : Y ⟶ T) (b : U ⟶ T) : Prop :=
  ∃ (W : Scheme.{0}) (h : W ⟶ U), Pulls h a f ∧ Pulls h b g

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
