module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePilot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitGood -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeForward -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillMarkDampDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBoundsDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds

-- internal

/-!
# Environment for trajectory proofs

`Steering` is a handle for the working hypotheses (`Wheel`);
they're validated from facts about the station
and the forward estimate. Also defines the prices used in
`Flights` and the precise regime (`Reed.Eligible`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

-- begin internal

section
open Wedge

class Wheel [Epoch] : Prop where
  sb : StationBounds
  good : Ev station.Good
  fg : flatStation.Good
  ready' : cfg.Ready
  winds : Ev station.Winds
  flatPeriod : flatStation.L = Δ
  rg : Source.Good cfg rates
  vs : Ev (station.v = rates)
  period : Ev (station.L = Δ)
  ladder : Ladder
  forward : Forward
  slow : GoodSlow K.g Spool.plain.slow
  damp : MarkDamp
  coercive : FlatCoercive

end

-- end internal

/-- The background facts used for the Host → Trajectory estimates. -/
@[class] public def Steering [Epoch] : Prop := /-impl-/ Wheel

theorem Steering.wheel [Epoch] [h : Steering] : Wheel := h -- internal

@[expose] public section

open Ribbon Wedge Cyl Ribbon.Launch

variable [Epoch]

/-- Tolerance for low comparisons to nominal. -/
def mist : ℋ ℝ := salt ^ (0.001 : ℝ)

/-- Decay gain used for trajectory (stronger gain .8 on y). -/
def liftGain := 0.3 * αs rates 0

namespace Reed

variable {n : ℕ} (D : Reed n) (A : ℋ Rail)

/-- A reed ready to launch: either regime of fields. -/
def Eligible :=
  (Rail.InnerPilot A ∧ D.Inner A) ∨ (Rail.OuterPilot A ∧ D.Outer A)

def plot : ℋ (X n → Launch) := fun q => A.launch (D.L q)

/-- Parameter cost paid in plotted estimates. Argument is absolute master time. -/
def fee : ℋ (ℝ → X n) := fun t => mist • D.pc t

/-- Price the launched trajectories. Argument: centered trajectory time. -/
def high (t : ℋ ℝ) : Meter n where
  k := ⊤
  R := D.R
  ℓ := A.c.s.ℓ
  c := liftGain
  κ := rates.κ
  pc := D.fee (t + A.c.center)

def low (t : ℋ ℝ) : Meter n where
  k := 200
  R := 1
  ℓ := 1
  c := liftGain
  κ := rates.κ
  pc := D.fee (t + A.c.center)

end Reed

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
