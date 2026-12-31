module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds

/-!
# Print-ray requests

Nominal station geometry at print epochs. Spatial momenta in Eulerian coordinates.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Cyl Ray

variable [Epoch]

/-- Launch direction of the reference printing shot. -/
def inkLaunchDir : ℋ (X 3) :=
  Classical.epsilon fun p => Passage.Print stationI station.wideZoom design p (printTime false)

@[expose] section

/-- Its direction at arrival. -/
def inkDir : ℋ (X 3) :=
  (dflow stationI gateTime (printTime false) (X.tail site, inkLaunchDir)).2

variable [Cur]

/-- Nominal print vertex (Eulerian). -/
def printAxis (late : Bool) : X 4 :=
  station.wideZoom.chart (X.cons (printTime late) focus)

/-- Allowed spatial momenta at a print vertex. -/
def InkOK (p : X 3) : Prop :=
  p ≠ 0 ∧ dist ((len p)⁻¹ • p) inkDir ≤ cluster ^ 3

/-- Launch phase obtained by tracing back from the requested momentum. -/
def inkLaunch (late : Bool) (p : X 3) : Phase 3 :=
  flow stationI 0 (printTime late) gateTime (X.tail (printAxis late), p)

end

variable [Cur]

/-- Geometry of requested launch. -/
structure InkFlight (C : ℝ) (late : Bool) (p : X 3) : Prop where
  launch : dist (event gateTime (inkLaunch late p)) site ≤ C * cluster ^ 2
  angle : dist (dir (inkLaunch late p)).2 inkLaunchDir ≤ C * cluster ^ 2
  freq : Ray.freq (inkLaunch late p) ∈ Set.Icc (C⁻¹ * len p) (C * len p)
  hit : flow stationI 0 gateTime (printTime late) (inkLaunch late p) =
    (X.tail (printAxis late), p)
  /-- Contraction against the orbit tangent. -/
  cross : cov (stationI (printAxis late)) 0 p ⬝ᵥ
    (jac station.orbit.phi (X.cons (printTime late) focus)).mv (X.cons 1 0) ≤
    -(C⁻¹ * len p)

/-- Print-ray geometry with ordinary margins. -/
structure InkGood (C : ℝ) : Prop where
  offset : printTime true = printTime false + cluster ^ 2
  short (late) : printTime late - gateTime ∈ Set.Icc C⁻¹ (design.τ / 4)
  window (late) : printTime late ∈ Set.Ioo 0 (Δ - 1)
  shot : Passage.Print stationI station.wideZoom design inkLaunchDir (printTime false)
  unit : len inkDir = 1
  flight (late) {p} : InkOK p → InkFlight C late p

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
