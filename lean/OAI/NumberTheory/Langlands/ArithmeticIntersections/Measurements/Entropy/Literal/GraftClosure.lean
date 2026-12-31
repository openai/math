module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Budget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Fund

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk

set_option autoImplicit false

public theorem budget {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue}
    {special : File V → Prop} (sl : StripLaw V special) : BudgetPrinciple special where
  existence l := l.existence
  descend l _ := l.descend
  behavior l _ := l.behavior sl
  single l _ := (l.graft sl).single sl
  split l _ hh t _ _ p hp o e r keep ε hε := by
    obtain ⟨n, b, rep, hk, cost⟩ := (l.graft sl).split sl hh t p hp o e r keep ε hε
    exact ⟨n, b, fun j => (rep j).replica, hk, cost⟩
  covers _ _ hh r hr a ha ready qual := Law.Gift.paid ⟨r, hr, a, ha, ready, qual⟩ sl hh

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
