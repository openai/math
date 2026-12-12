module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ThermalScales

/-! Candles for the laurentComplex construction; *Arithmetic estimates* §K syntax. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink.Grid

/-- Packed thermal parameters at k. -/
structure ThermalData (k : ℝ) where
  c : GateScale k
  [policy : c.fuel.Policy]
  [flagTemplateLaws : Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
  [matchedTemperature : c.fuel.MatchedTemperature]
  east : ∀ i, c.pod.s i = .east

attribute [instance] ThermalData.policy ThermalData.flagTemplateLaws ThermalData.matchedTemperature

abbrev ThermalData.engine {k} (s : ThermalData k) : Engine := ⟨s.c.fuel⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport
