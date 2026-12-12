module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Digit
public import OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpacesProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [scoped instance] OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpaceLaws.holds

/-- Packs the thermal data at one k, as used at each k of a ThermalSequence (cf. CuspComparison). -/
structure Engine where
  fuel : ThermalInput
  [policy : fuel.Policy]
  [flagTemplateLaws : Fact (FlagTests.FlagTemplateLaws fuel.C)]
  [matchedTemperature : fuel.MatchedTemperature]

attribute [instance] Engine.policy Engine.flagTemplateLaws Engine.matchedTemperature

abbrev Engine.arena (e : Engine) : Arena := e.fuel.A
abbrev Engine.k (e : Engine) : ℝ := e.fuel.k

end OAI.AlgebraicGeometry.ZilberPink.Grid
