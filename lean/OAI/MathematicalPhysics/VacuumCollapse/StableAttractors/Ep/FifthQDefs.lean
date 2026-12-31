module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendSpot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Flare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetSensor

-- internal

/-!
# Outputs of the dark probe construction

Opaque to limit dependencies; for the
definitions behind the wave and program see `Q.Flare`. Construction
downstream of placement, tuning, calibrated emission shots, detector
templates, low prescription and branch symbols; no planner/controller
choices needed yet.

Contracts in `Close.QMoves` and `Q.Sense`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Fifth

/-- Static program of emitting spots for the probes, Q price. -/
def albumQ [Epoch] : ℋ Album := /-impl-/
  Q.dotsAll

/-- The resulting probe contribution to the wave, given the metric
increment. Needed through `workV 30`. -/
def waveQ [Epoch] : ℋ (TenF → TenF) := /-impl-/
  fun h => Q.wave (lowLF h)

/-- Detector output on `waveQ`. Index is **arrival epoch**. -/
def sampleQ [Epoch] : ℋ (TenF → ℤ → Probe → Bool → ℂ) := /-impl-/
  fun h i p b => sensor i p b (waveQ h)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
