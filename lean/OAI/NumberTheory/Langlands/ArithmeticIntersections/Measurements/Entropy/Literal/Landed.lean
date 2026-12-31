module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Step.Armed.Arrive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Hatch

/-!
# Delivery of actual packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


variable [SaveAPI]

/-- Leaf register transport along a shadow. -/
theorem reflects (V : Venue) : Reflects V := shadow_reflects

/-- Desk portfolios carried by armed recipes command K packets
at any minimal prices. -/
theorem delivers {P} [StripLaw V P] [BudgetPrinciple P]
    (l : Law P) {h} (hh : l.MinimalHeight h) : Delivers P l.rigid h where
  hatch := hatch_marks
  pay s legal _ _ t _ armed _ he := by
    have gen : Generated P armed.promote.file := .step _ _ legal
    have got := armed.arrives (StripLaw.edged gen) l.rigid
    exact got.pay l hh legal he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
