module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Conclusion
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitEstimates
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightCondition

/-!
# Mumford–Tate task
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

abbrev MumfordTateBound : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [Grid.BandRules M] (X : InternalSystem),
    ☆(X.X.Good) → ☆(X.X.HasTate) → ☆(MumfordTate.WeightCondition X.X) → LimitedSize X →
      Availability.Available X → MumfordTate.HodgeEstimates X

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
