module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Definition
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField RegularStages

variable [Scale] [p : Params]

abbrev HighJet := VJet (p.K 1070)

abbrev Jet : VS := VS.of (CCad HighJet)

abbrev Rate : VS := VS.of (MCad 𝓡)

abbrev Vec : VS := VS.of (MCad AsymptoticVector3)

/-- Offset (post-cut similarity parameter offset, narrow regular-field offset).
The latter is used only via its restriction to the test interval. -/
abbrev Offset : VS := VS.r ×ₚ Jet

/-- Regular deviation k (slot time); rate excess and singular deviation j
(**child time**); offset. -/
abbrev Input : VS := Jet ×ₚ Rate ×ₚ Jet ×ₚ Offset

/-- Regular input in raw slot coordinates, rate excess, accumulated excess. -/
abbrev Slotting : VS := Jet ×ₚ Rate ×ₚ Rate

/-- Main feed. ((regular narrow, regular wide),
(Main rate excess, viscosity factors pre/post),
(singular position parameter, singular jet, length post)). -/
abbrev Feed : VS :=
  (Jet ×ₚ Jet) ×ₚ ((Rate ×ₚ VS.r ×ₚ VS.r) ×ₚ (Vec ×ₚ Jet ×ₚ VS.r))

/-- Parameters (spin, length, translation) to give a positive similarity
(or a derivative). -/
abbrev Chart : VS := Vec ×ₚ Rate ×ₚ Vec

/-- Frame F parameters (spin, length, translation, boost). -/
abbrev Frame : VS := Vec ×ₚ Rate ×ₚ Vec ×ₚ Vec

/-- ((current regular, F), M (length, translation, boost),
C (translation, boost)). -/
abbrev Note : VS :=
  (Jet ×ₚ Frame) ×ₚ ((Rate ×ₚ Vec ×ₚ Vec) ×ₚ (Vec ×ₚ Vec))

/-- ToMain chart with time derivative, Side chart with time derivative,
and Main chart. -/
abbrev Travel : VS := (Chart ×ₚ Chart) ×ₚ (Chart ×ₚ Chart) ×ₚ Chart

abbrev Gear : VS := (Slotting ×ₚ Feed) ×ₚ (Note ×ₚ Travel)

/-! Trip and Minus projections (phase clips; Trip0, Minus each need Jet only). -/

/-- Slotting regular, rate excess, ToMain chart pair, viscosity factor (pre). -/
abbrev Feed1 : VS := (Jet ×ₚ Rate) ×ₚ (Chart ×ₚ Chart) ×ₚ VS.r

/-- Slotting regular, rate excess, Side chart pair, Main chart. -/
abbrev Feed2 : VS := (Jet ×ₚ Rate) ×ₚ (Chart ×ₚ Chart) ×ₚ Chart

/-- Gear with phase-clipped feeds for Minus, Trip0, Trip1, Trip2. -/
abbrev Bundle : VS := Gear ×ₚ ((Jet ×ₚ Jet) ×ₚ Feed1 ×ₚ Feed2)

/-- Stage in the modeled solver. Defined after calibration. -/
class Ops where
  pose : Input ⇝ Bundle

/-! Raw payloads (for operations at a single scale). -/

namespace Raw

abbrev Jet := Cad HighJet
abbrev Rate := Cad ℝ
abbrev Vec := Cad (Fin 3 → ℝ)

abbrev Offset := ℝ × Jet
abbrev Input := Jet × Rate × Jet × Offset

abbrev Slotting := Jet × Rate × Rate
abbrev Feed :=
  (Jet × Jet) × ((Rate × ℝ × ℝ) × (Vec × Jet × ℝ))

abbrev Chart := Vec × Rate × Vec
abbrev Frame := Vec × Rate × Vec × Vec
abbrev Note :=
  (Jet × Frame) × ((Rate × Vec × Vec) × (Vec × Vec))

abbrev Travel := (Chart × Chart) × (Chart × Chart) × Chart
abbrev Gear := (Slotting × Feed) × (Note × Travel)

abbrev Feed1 := (Jet × Rate) × (Chart × Chart) × ℝ
abbrev Feed2 := (Jet × Rate) × (Chart × Chart) × Chart

abbrev Bundle := Gear × ((Jet × Jet) × Feed1 × Feed2)

end Raw

example : Bundle.raw = (fun _ => Raw.Bundle) := rfl
example : Input.raw = (fun _ => Raw.Input) := rfl

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
