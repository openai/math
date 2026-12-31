module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferNominal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.OneHarmonicField


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.NominalLaunch

open Analysis.AsymptoticField HarmonicTransfer Transfer Program

/-! ## Ingredients -/

variable [Scale] [p : Params]

/-- Minus chamber and two-way ferry during the gap window. -/
class Gap where
  pulse : Wave 2

/-- A dwell program for observation, between the approach stretch and shear. -/
class Dwell where
  dwell : TwoRegionControl.Dwell

/-- A scalar shear modulation for observation. -/
class Pilot where
  pilot : 𝓡 → 𝓡

/-- The command for Main prior to launch of the Paper II program. -/
class Main where
  pulse : Wave 2

class GapReady [Gap] : Prop where
  active : TwoRegionControl.Active TwoRegionControl.tGap TwoRegionControl.tLoad Gap.pulse
    (TwoRegionControl.e 145)

class DwellReady [Dwell] : Prop where
  good : Dwell.dwell.Good

class PilotReady [Pilot] : Prop where
  pilot : TwoRegionControl.Shear.Pilot Pilot.pilot

-- For readiness of Main, see Delivery (`MainReady`).

/-- Degree-at-most-two beacon pulse, part of Main. Fixed timing. -/
class Insignia where
  pulse : Wave 2

class Insignia.Ready [Insignia] : Prop where
  active : TwoRegionControl.Active 0.11 0.12 Insignia.pulse (TwoRegionControl.e 212)

/-- The Main program incorporates the beacon pulse exactly. -/
class Embossed [Insignia] [Main] : Prop where
  agree : Set.EqOn Main.pulse Insignia.pulse (Set.Icc TwoRegionControl.tTurn 0.13)

/-! ## Combining -/

/-- Early programs. -/
class Early where
  base : TwoRegionControl.Base

/-- Ingredient assembly, including choice of stretch. Keeping `Early`
as its own datum means we can work with assembled programs without
always taking all ingredient inputs. -/
class Fits [Gap] [Dwell] [Pilot] [Main] [Early] : Prop where
  gap : Early.base.gap = Gap.pulse
  dwell : Early.base.dwell = Dwell.dwell
  pilot : Early.base.pilot = Pilot.pilot
  q : Early.base.q ^ 4 = cpowN (p.B 1000 * p.S 981)
  main : Early.base.main = Main.pulse

/-- Programs as input to CW (early ingredients plus the nominal Main tail). -/
def plans [Capacity] [Early] [Nominal] :=
  { Early.base with main := Early.base.main + Nominal.main }

/-! ## Payload -/

open TwoRegionControl

variable [Capacity]

/-- Stretch schedules and transit-to-main chart. -/
class Routes where
  ramps : TwoRegionControl.Ramps
  transit : TwoRegionControl.Wind

/-- Payload, connecting the resulting commission with our plans. -/
class Playback [Early] [Nominal] [Commission] [Routes] : Prop where
  good : plans.Good
  plays : TwoRegionControl.Plays Commission.rule Nominal.shore plans Routes.ramps Routes.transit
  gap {b a t} : Breeze b → a ∈ anchorBox → t ∈ Set.Icc tGap tLoad →
    command (Commission.rule.respond b a) t = VJet.ceval (Early.base.gap t)

end StableCascade.NominalLaunch

end

end OAI.MathematicalPhysics.NavierStokes
