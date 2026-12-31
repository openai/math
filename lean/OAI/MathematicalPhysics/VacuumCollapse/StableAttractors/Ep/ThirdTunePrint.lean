module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrism
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseSpots -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneRequest

-- internal

/-!
# Printing and detector probing

Centered aligned coordinates, metric and actual probe ray
(QLine.2). See `Photo` and `ProbeAPI` for the guarantees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open ER Ray

variable [Epoch]

@[expose] section

variable [Cur]

/-- Centering event. -/
def vertex (late : Bool) : X 4 := X.cons (printTime late) Cyl.focus

def vertexAt (late : Bool) (i : ℤ) : X 4 :=
  X.cons (printTime late + mark i) Cyl.focus

/-- Centered aligned → Eulerian. -/
def fromPrint (late : Bool) (i : ℤ) (x : X 4) : X 4 :=
  chart (x + vertexAt late i)

/-- Eulerian → centered aligned. -/
def toPrint (late : Bool) (i : ℤ) (x : X 4) : X 4 :=
  chartInv x - vertexAt late i

/-- Low metric in aligned coordinates. -/
def aligned0 : X 4 → Mat 4 := tensor (pullTen chart g0)

/-- Its centered version. -/
def print0 (late : Bool) (x : X 4) : Mat 4 := aligned0 (x + vertex late)

/-- Its corresponding physical metric with conformal factor one on slice 0. -/
def phys0 (late : Bool) (x : X 4) : Mat 4 := Real.exp (-2 * x 0) • print0 late x

/-- Detector time relative to the main launch (early epoch). -/
def probeEnd : ℝ := gateTime + mark probeLag - printTime false

end

-- begin internal

/-! To define `probeRay`, work in the copy with detector in
period zero, hence printing at `Target.launch`. Shoot (mostly
backwards) from the detector in comoving coordinates (`ride`).
Convert to centered aligned (`atTime`) and rescale momentum
as requested at print. -/

namespace PhotoRay

variable [Cur]

private def zoom : Wedge.Zoom := ⟨tensor g0, chart, chartInv, rates⟩

variable (P : Fifth.Probe)

private def cast : Kit.Cast := .probe (detAddr P) 0

/-- Detector phase, normalized Eulerian momentum. -/
private abbrev detector := dir ((sill (detAddr P)).center Kit.ghost)

private def endState : Phase 3 :=
  zoom.read gateTime gateTime (detector P)

private def ride (t : ℝ) : Phase 3 :=
  Ray.flow (zoom.moving gateTime) 0 gateTime t (endState P)

private def atTime (s : ℝ) : Phase 3 :=
  let t := s + Target.launch
  Wedge.dilPhase rates (Wedge.depth rates gateTime t) (ride P t)

private def pitch : ℝ := P.freq K.val / (-(atTime P 0).2 0)

end PhotoRay

-- end internal

/-- Probe ray in centered aligned coordinates for the early epoch.
Momentum normalization by the probe's requested frequency at launch. -/
def probeRay : ℋ (Fifth.Probe → ℝ → Phase 3) := /-impl-/
  fun P s =>
    dil (K.val ^ q * PhotoRay.pitch P) (PhotoRay.atTime P s)

/-- Ray stopping time (after exiting). -/
def probeStop : ℋ (Fifth.Probe → ℝ) := /-impl-/
  fun P =>
    (PhotoRay.cast P).stop 50 - Target.launch

/-- Probe ray domain. -/
@[expose] def probeWindow [Cur] (p : Fifth.Probe) : Set ℝ :=
  Set.Icc (- (2 * Δ)) (probeStop p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
