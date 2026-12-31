module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Roll

/-!
# Fresh-scale fan: simultaneous advancement in a portfolio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

namespace Postflight


variable {J L : Type} [Finite L]

/-- Advance copies of all the actors. -/
def fan (A : Stack V L) (a : J → Actor L) (σ : Scale) (z : J → ℝ) :=
  A σ 0 ⊔ ⨆ j, (a j).b.send (a j).x σ (z j)

open scoped Classical in
/-- All advance t except j advances t+d. -/
def pulse (j : J) (d t : ℝ) (i : J) := t + if i = j then d else 0

/-- Joint readiness, with slot n fresh. -/
structure FreeTick [Finite J] (A : Stack V L) (a : J → Actor L) (n : ℕ) : Prop where
  ready : Ready A (roll a)
  uses : Scale.Uses n A
  clock (j) : Scale.Uses n (a j).b.clock.read

end Postflight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
