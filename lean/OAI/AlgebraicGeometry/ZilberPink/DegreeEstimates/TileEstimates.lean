module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Individual
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Rank
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitEstimates

/-!
# Properties needed from arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

structure Finished [M : World] [Arith M] (X : InternalSystem) : Prop where
  jet : Jet.Rank X
  mt : MumfordTate.HodgeEstimates X

abbrev TileBounds : Prop := Individual Finished

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
