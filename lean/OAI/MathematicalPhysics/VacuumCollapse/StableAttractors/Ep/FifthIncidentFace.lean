module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Observe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.SignalDefs

-- internal

/-!
# Face responses and beam observations

Nominal incident response tables
of the final emitting gates. For a fixed row, all epochs and spots using that row share a
common nominal table. Likewise a single variation table for a given
epoch and LF direction, early.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon

/-- Nominal response table of one printing row.

Second argument `fast` selects fast (true) or bias (false); this
is irrelevant except with late actuators.
-/
def printFace [Epoch] : ℋ (Fibre → Bool → Face) := /-impl-/
  fun f fast => ⟨Incident.frame f, (Incident.cal 0 f fast).coef⟩

/-- Response-table variation for early beams, epoch `i`,
LF direction `l`. -/
def dFace [Epoch] : ℋ (ℤ → LF → Fibre → FaceCoef) := /-impl-/
  fun i l f n α x => printVar l (fun e => (Incident.probe i f e).coef n α x)

@[expose] section

variable [Epoch] [Cur]

/-- Polarization multiplier for one printing row. -/
def printM (f : Fibre) (fast : Bool) : X 4 → ℂ :=
  M (sight f) (printFace f fast)

/-- Beam observations of a variation (early). -/
def printObs (i : ℤ) (l : LF) (f : Fibre) : Obs :=
  observe (nom false) (sight f) (printFace f true)
    (dPrint false i l) (printFix i l) (dFace i l f)

/-- Real reset of all printing beams (1/4 of the scalar
reset of the printed wave). -/
def printBias (i : ℤ) (l : LF) : ℝ :=
  (printObs i l (.early 0)).bias 0

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
