module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Flare
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Input
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferNominal
public import OAI.Analysis.AsymptoticField.Trajectory.Definition


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PacketTravel

open Analysis.AsymptoticField StableCascade TwoRegionControl Set Metric
open scoped FastCol

variable [Scale] [p : Params]

open Program

/-! ## Dock and sail -/

/-- A maneuver for two cohorts. -/
structure Ferry where
  wave : Wave 2
  high : Wind
  low : Wind

/-- Actuated translation of one cohort. -/
structure FerriesOne (a b : 𝓡) (U : Set AsymptoticVector3) (shift : AsymptoticVector3) (wave : Wave 2)
    (F : Wind) : Prop
    extends Return.Rides (Icc a b) U (e 171) (fun t => VJet.ceval (wave t)) F where
  openU : IsOpen U
  start {x} : x ∈ U → F a x = x
  finish {x} : x ∈ U → F b x = shift + x
  loc {t x} : t ∈ Icc a b → x ∈ U → ‖F t x‖ ≤ ‖spanW (-7)‖
  co {t x y} : t ∈ Icc a b → x ∈ U → y ∈ U → ‖x - y‖ ≤ e 171 * ‖F t x - F t y‖

structure Ferries (a b : 𝓡) (U L : Set AsymptoticVector3)
    (u l : AsymptoticVector3) (f : Ferry) : Prop where
  active : Active a b f.wave (e 175)
  high : FerriesOne a b U u f.wave f.high
  low : FerriesOne a b L l f.wave f.low
  gap {t x y} : t ∈ Icc a b → x ∈ U → y ∈ L → (e 171)⁻¹ ≤ ‖f.high t x - f.low t y‖

/-- Dock holds the protected recipient reserve fixed at endpoints. -/
def dockHigh : Set AsymptoticVector3 := {x | clen (x - recipient) < 0.6 * gift}

/-- Dock takes the Side arrivals to donor. -/
def dockLow : Set AsymptoticVector3 := closedBall 0 ‖spanW 0.92‖

/-- Sail takes the Side departures to Side; also transports material on
a strip extending farther horizontally. -/
def sailHigh : Set AsymptoticVector3 :=
  {x | ‖x - recipient‖ ≤ ‖spanW 0.81‖ ∧ ‖x 2‖ ≤ ‖spanW 0.92‖}

/-- Sail moves ToMain to the main region near the origin. -/
def sailLow [Offset] : Set AsymptoticVector3 := closedBall cabinShift ‖spanW 0.92‖

class Passage where
  dock : Ferry
  sail : Ferry

class GoodPassage [Offset] [Passage] : Prop where
  dock : Ferries tGap Guard.sStart dockHigh dockLow 0 donor Passage.dock
  sail : Ferries Guard.sEnd tLoad sailHigh sailLow (pSide - recipient) (-cabinShift) Passage.sail

/-! ## Minus -/

open Guard

class Minus where
  wave : Wave 2

class GoodMinus [Minus] : Prop where
  active : Active Guard.sStart Guard.sEnd Minus.wave (e 145.2)
  frilled : ∃ m, Main.Frilled Guard.sStart Guard.sEnd Minus.wave m

/-! ## Commissioned commands -/

section

open Transfer

variable [Capacity] [Commission]

/-- Passage commands on the commissioned rule. -/
class PassageWorks [Passage] : Prop where
  dock {b a} : Breeze b → a ∈ anchorBox → ∀ t ∈ Icc tGap Guard.sStart,
    command (Commission.rule.respond b a) t = VJet.ceval (Passage.dock.wave t)
  sail {b a} : Breeze b → a ∈ anchorBox → ∀ t ∈ Icc Guard.sEnd tLoad,
    command (Commission.rule.respond b a) t = VJet.ceval (Passage.sail.wave t)

/-- Minus chamber command. -/
class MinusWorks [Minus] : Prop where
  minus {b a} : Breeze b → a ∈ anchorBox → ∀ t ∈ Guard.sSpan,
    command (Commission.rule.respond b a) t = VJet.ceval (Minus.wave t)

end

/-! ## Reserve return -/

open Guard.Keel

/-- Arrival aim, as the minus chamber starts. -/
def arriveAim (x : AsymptoticVector3) : Prop := clen (x - recipient) ≤ 0.51 * gift

/-- Year-end aim, pulled back from child-slot units. -/
def yearAim (x : AsymptoticVector3) : Prop := clen (Nscl • x - recipient) ≤ spanW 0.805

/-- Nominal-slot estimates on perturbed trajectories and variations. -/
class ReserveReturn [Guard.Keel] [Guard.Patch] : Prop where
  arrive {x : CCurve AsymptoticVector3} : x.Tracks (Icc 0 Guard.sStart)
    (Guard.micro 290) v → arriveAim (x Guard.sStart) →
    clen (x 0 - recipient) ≤ spanW 0.815
  arrive_bill {q : CTrail} : q.Along (Icc 0 Guard.sStart)
    (Guard.micro 290) v → arriveAim (q.x Guard.sStart) →
    q.amount Guard.sStart - q.amount 0 ≤ clog (ns (0.001 * Ex.ap))
  strip {x : CCurve AsymptoticVector3} : x.Tracks (Icc Guard.sEnd tBack)
    (Guard.micro 290) v → Patch.allowed (x tBack) →
    clen (x Guard.sEnd - recipient) ≤ 0.139 * gift
  year {x : CCurve AsymptoticVector3} : x.Tracks (Icc Guard.sEnd 1)
    (Guard.micro 290) v → yearAim (x 1) →
    clen (x Guard.sEnd - subreserve) ≤ spanW 0.84
  year_bill {q : CTrail} : q.Along (Icc Guard.sEnd 1) (Guard.micro 290) v → yearAim (q.x 1) →
    q.amount 1 - q.amount Guard.sEnd ≤ clog (ns (2 - 1.5 * Ex.ap))

end StableCascade.PacketTravel

end

end OAI.MathematicalPhysics.NavierStokes
