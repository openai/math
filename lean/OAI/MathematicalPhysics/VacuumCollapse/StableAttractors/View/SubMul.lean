module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Combining weights

Just the definition, for APIs. For the estimates themselves
see `View.Algebra`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

/-- Accepts pointwise products from two views, in domain and weight. -/
def SubMul {K : Scale} {E : Type} (d l r : View K E) : Prop :=
  ∀ x : ℋ E, d.has x →
    l.has x ∧ r.has x ∧ K.g.Dom (l.w x * r.w x) (d.w x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
