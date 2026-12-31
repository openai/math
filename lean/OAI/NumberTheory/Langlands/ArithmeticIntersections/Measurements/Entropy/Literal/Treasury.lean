module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Selection.Foundry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Close
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Landed

/-!
# Closing the K economy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Desk

set_option autoImplicit false

variable [VerticalSystem] [SaveAPI]

theorem pricing_of_venue (V : Venue) : Pricing V :=
  pricing (reflects V) (fun _ s => s.budget) (fun _ s => s.funds)

/-- A Teller from the actual economy with its reward law. -/
def Selection.teller {V : Venue} {P : File V → Prop} (s : Selection P)
    {l : Law P} {h} (k : l.MinimalHeight h) : Teller V where
  P := P
  rigid := l.rigid
  h := h
  h_nonneg := k.1.nonneg
  h_phi := k.1.le_phi _
  admit := admits_bundles s.strip s.start
  deliver := by
    have := s.strip
    have := s.budget
    exact delivers l k

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
