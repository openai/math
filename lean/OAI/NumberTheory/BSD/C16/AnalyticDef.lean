module

public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.BSD.Statement

@[expose] public section

namespace OAI.NumberTheory.BSD

/-- Deduce the analytic inputs for the same curve, L-function and multiplicity. -/
class EstablishAnalyticInput : Prop where
  step (E : RankCircuits.EC.Geo) (a : ℕ) (L : ℂ → ℂ) :
    EllipticRank.IsLFunction (E.over ℚ) L →
    analyticOrderAt L 1 = (a : ℕ∞) →
    AnalyticInput E a

end OAI.NumberTheory.BSD
