module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Main
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.JetRank
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.GroupBound
public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationImplication
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalEstimates

/-!
# DegreeEstimates objective
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

abbrev LocalPeriodBound : Prop :=
  ∀ [Tangent.Current], Availability.GenerationImpliesAvailability → ReturnEstimates.Bridges → (∀ᵂ M, Grid.BandRules M) →
    JetRankEstimate → MumfordTateBound → PeriodEstimates

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
