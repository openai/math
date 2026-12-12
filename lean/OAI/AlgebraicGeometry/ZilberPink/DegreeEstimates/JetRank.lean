module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Conclusion
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Rank

/-!
# Jet task
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

abbrev JetRankEstimate : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [Grid.BandRules M] (X : InternalSystem),
    ☆(X.X.Good) → LimitedSize X → Availability.Available X → Jet.Rank X

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
