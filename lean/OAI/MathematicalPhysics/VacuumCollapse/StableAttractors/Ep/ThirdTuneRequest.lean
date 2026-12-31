module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrism
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseProbe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

-- internal

/-!
# Detector pre-targets

Detector requests used in placing the nominal gates.
Downstream of the station and probe grid design, upstream of seat placement.
See Kit.5, QLine.2.

Use the station (`wideZoom`): shoot the reference detector ray back
to launch (`sample`), take grid displacements in test variables,
and shoot forward again (`desire`). Try for these detector phases.
This engineers an asymptotically undistorted grid at launch. A
fallback in `probeRequest` simplifies the logic of verifying the
construction (don't have to estimate `desire` right away); see
`Photo` and `ProbeAPI` for the actual guarantees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Ray

-- begin internal

namespace Target

variable [Epoch]

def seed : Phase 3 := (X.tail site, design.fan)

section
variable [Cur]

def launch : ℝ := printTime false - mark probeLag
def sample : Phase 3 := station.wideZoom.sample gateTime gateTime seed launch

-- At launch, comoving → test-scaled

def ratio : ℝ := K.val ^ j * Wedge.depth rates gateTime launch
def send : Phase 3 → Phase 3 := Wedge.dilPhase rates ratio

end

-- At test scale project to the five coordinates (positive scaling of covector dropped)

def screen (z : Phase 3) : X 5 := Fin.append z.1 (fun i => z.2 i.succ / (-z.2 0))

def shift (z : Phase 3) (w : X 5) : Phase 3 :=
  (fun i => w (i.castAdd 2), X.cons 0 fun i => (-z.2 0) * w (i.natAdd 3))

section
variable [Cur]

def center : X 5 := screen (send sample)

/-- Result of shifting from center to grid point, in comoving phase. -/
def draw (p : Fifth.Probe) : Phase 3 :=
  sample + cluster ^ 2 • Wedge.dilPhase rates ratio⁻¹ (shift (send sample) p.grid)

/-- Gate phase from this initial datum. -/
def desire (p : Fifth.Probe) : Phase 3 :=
  station.wideZoom.emit gateTime gateTime
    (flow (station.wideZoom.moving gateTime) 0 launch gateTime (draw p))

end

-- For the order of construction: fallback allowed if request too far.
-- Will not activate, by probe ray analysis.

def OK : Prop := ∀ p : ℋ Fifth.Probe,
  Ev (freq (dir (desire p)) = 1) ∧
  ordinary.Dom (dir (desire p) - seed) (cluster ^ 2)

end Target

open Target

-- end internal

/-- At the gate time: desired normalized phase point (Eulerian). -/
public def probeRequest [Epoch] : ℋ (Fifth.Probe → Phase 3) := /-impl-/ by
  classical
  exact fun p => if OK then dir (desire p) else seed

/-- Center of the pre-targeted grid in test variables. -/
public def probeCenter [Epoch] : ℋ (X 5) := /-impl-/
  center

public theorem probe_request [Epoch] (fan : len design.fan = 1) (p : ℋ Fifth.Probe) :
    Ev (freq (probeRequest p) = 1) ∧
    ordinary.Dom (probeRequest p - (X.tail site, design.fan)) (cluster ^ 2) := /-impl-/ by
  by_cases ho : OK
  · simpa only [probeRequest, ite_eq_left ho] using! ho p
  · simp only [probeRequest, ite_eq_right ho]
    refine ⟨Ev.all fun {_} => fan, ?_⟩
    simp only [seed, sub_self]
    exact .zero

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
