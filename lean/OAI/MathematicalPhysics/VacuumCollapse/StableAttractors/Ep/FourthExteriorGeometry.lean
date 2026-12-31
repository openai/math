module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Exterior marker estimates

The two solves (`Side` inner for annulus, outer for exterior) have **global**
start and end markers. In the region of interest:
* inlet levels are spacelike (positive speed at least an ordinary constant);
* end levels are spacelike up to a small layer near 0;
* through level 0 and slightly beyond, a local slight tilt of the end marker
  by time makes its levels spacelike.

See EXPlan; the nested layers can use the
same marker, having first smoothed the radial certificate.

`markersX` (in Markers) provides `MarkersX`, with a part `MarkerPointX`
at a given carrier frequency. Speed statements hold for any future unit-time vector
of a metric close to station in value (constants ordinary along the sequence).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Cyl
open scoped Real
open Set (Icc)

section
variable [Epoch] [Cur]

/-- Marker speed estimates in direction `v`. -/
structure SpeedX (C : ℝ) (s : Side) (x v : X 4) : Prop where
  /-- Temporal orientation near the inlet. -/
  start : startX s x ∈ Icc 0.15 60 →
    C⁻¹ ≤ fderiv ℝ (startX s) x v
  /-- No return (up to the smoothing/perturbation error). -/
  post : 0.15 ≤ startX s x →
    -(widthX^8) - C * max (postX s x) 0 ≤ fderiv ℝ (postX s) x v
  pre : 0.15 ≤ startX s x → postX s x ≤ -widthX →
    widthX^2 ≤ fderiv ℝ (postX s) x v
  annulus : s = .inner → 0.15 ≤ startX s x →
    C⁻¹ * startX s x ≤ fderiv ℝ (startX s) x v
  exterior : s = .outer → startX s x ≤ 60 →
    C⁻¹ ≤ fderiv ℝ (startX s) x v

/-- Geometry estimates at fixed carrier frequency. -/
structure MarkerPointX (C : ℝ) : Prop where
  start (s : Side) : PerX Δ (startX s)
  post (s : Side) : PerX Δ (postX s)
  start_reg (s : Side) : COn ⊤ (startX s) Set.univ
  post_reg (s : Side) : COn ⊤ (postX s) Set.univ
  delta_pos : 0 < rimDelta
  start_dist (s : Side) (x y : X 4) :
    dist (startX s x) (startX s y) ≤ (C / rimDelta) * dist x y
  post_dist (s : Side) (x y : X 4) :
    dist (postX s x) (postX s y) ≤ C * dist x y
  start_annulus (x : X 4) : startX .inner x = Ep.radial x / rimDelta
  post_annulus (x : X 4) : postX .inner x = Ep.radial x - 0.7
  start_overlap (x : X 4) : x ∈ over → startX .outer x = 200 * (1 - rad x)
  post_overlap (x : X 4) : x ∈ over →
    postX .inner x = rad x - 0.95 ∧ postX .outer x = 0.25 - rad x
  short (x : X 4) : rad x ≤ 0.5 →
    postX .inner x ≤ -0.3 ∧ 90 ≤ startX .outer x
  outside (x : X 4) : ‖X.tail x‖ ≤ π → 1 ≤ rad x →
    0.03 ≤ postX .inner x ∧ startX .outer x ≤ 0
  /-- Inlet and end are disjoint, globally on torus. -/
  apart (s : Side) (x : X 4) :
    startX s x ≤ 60 → postX s x ≤ -0.3
  /-- Zones defined on the torus lie in the cylinder. -/
  fits (s : Side) (x : X 4) : ‖X.tail x‖ ≤ π →
    0.15 ≤ startX s x → postX s x ≤ 0.01 → rad x ≤ 0.9999
  speed (s : Side) (x : X 4) (g : Mat 4) (v : X 4) : x ∈ tube 1 →
    dist g (station.G s x) ≤ widthX^12 → Temporal g → v 0 = 1 → Future g dtCov v →
    SpeedX C s x v
  slope (s : Side) (x : X 4) : x ∈ tube 1 → |postX s x| ≤ C⁻¹ →
    C⁻¹ ≤ ‖fderiv ℝ (postX s) x‖
  /-- Post sign locates horizon, with accuracy better than solution layer. -/
  pre_gap (x : X 4) : x ∈ tube 1 →
    postX .outer x ≤ widthX^8 + C * max (-gap (station.H .outer) x) 0
  post_gap (x : X 4) : x ∈ tube 1 →
    -gap (station.H .outer) x ≤ widthX^8 + C * max (postX .outer x) 0

end

/-- Package: geometry, derivative costs, zone regularity. -/
structure MarkersX [Epoch] : Prop where
  point : ∃ C : ℝ, 1 ≤ C ∧ Ev (MarkerPointX C)
  delta : H.Mag 0 rimDelta
  delta_cv : Cv rimDelta 0
  start (s : Side) : (View.all H _).Band 0 0 0 (startX s)
  post (s : Side) : (View.all H _).Band (Ep.preM / 2) (11 * υX) 0 (postX s)
  zone (s : Side) (a b : ℋ ℝ) : Ev (a ∈ Icc 0.25 60) → Cv b 0 →
    (View.of H (zoneX s a b)).Reg 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
