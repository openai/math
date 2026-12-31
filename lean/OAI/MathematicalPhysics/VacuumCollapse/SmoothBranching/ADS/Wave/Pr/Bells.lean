module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGLaunchBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger

/-!
# Controls to use with the pilot

Reflecting proof. See ADS `iprice`.

To realize the control columns, we will use calibrated electric curvature
readings. Besides the time aperture we must mark an angular frame. To
probe even at first order when the calibration is active we also include
compensating columns and allow rows on the controls. Here we describe
these additions and the properties of the resulting columns. We'll use
them when solving the system at fixed phase increments.

See `BellsOK`. In particular:

* Divide at the new setting: authorize probing, including
  widths and admissibility for satellite degree division.
* Control rows (`sway`), compensating columns (`latch`) are exact
  specifications to use with the nonlinear system; force bounds on
  these columns by testing.
* At the lit basepoint, compare with the model columns.
* For actual (not satellite-divided) regular waves, there will also be
  a near-axis pole and a transverse signal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Screen

variable [Request] [Design] [Block] [Loom]

abbrev Tabs := Site → Knobs

class Bells where
  marks : Marks
  signal : Tabs → Signal
  sway : Tabs → Axis
  latch : Tabs → Bank → Bank

namespace Bells

variable [Bells] [Beacon]

def helm (w : Tabs) : Helm :=
  .play Beacon.pilot marks (signal w)

/-- Activation price. -/
abbrev fee : ℝ := (s 211 : ℝ) * life

variable [OptNorm] [SecNorm] [Tidy] [Portal] [Loft] [Vapor] [Lit]

/-- Conditions to use a given control. -/
structure CanPlay (v : Boat) (ext : Bool) (r : ℝ) (w : Tabs) : Prop where
  deck : v.Deck Loft.tray ext r
  tier : baseTier ≤ r
  near : v.Near Lit.x.day (2 * life)
  lifts : Lifts w
  price : Price fee w

/-- Permission and closure laws. -/
structure Rung (v : Boat) (ext : Bool) (r : ℝ) (w : Tabs) : Prop where
  divide : v.Divide (helm w) Loft.tray ext r
  fits : Bank.Fits Loft.tray ext r (latch w v.x)
  price : Price (fee - c 120) (latch w v.x)
  tap (i : Site) (j : Clr) (lam : K) :
    phaseTap lam (latch w v.x i) (v.x i) j = 0
  closes {lam} : lam ∈ occPool → sway w = 0 → ∀ {p},
    Price p (Bank.costPair lam (latch w v.x) (Bank.rTime v.grid v.x)) →
    Price p (Bank.costPair lam (latch w v.x) (Bank.rTurn axisZ v.x)) →
    Price (p - c 120) (latch w v.x)

/-- Insertion derivative at the lit station. -/
def insertion (w : Tabs) : Bank :=
  difZ (fun t : K =>
    Lit.x.day.divG (helm (t • w)) Lit.x.lam + latch (t • w) Lit.x.X) 0 1

def pose (v : Boat) : KMat 3 3 :=
  getQ (centerConn v.reg)

/-- Axis and transverse signal from regular filling. -/
structure Shine (v : Boat) : Prop where
  pose_near : Price (0.45 * lumen) (pose v - 1)
  electric : ∃ t j, j ≠ 2 ∧ ¬ High (lumen + c 169)
    ((Spectrum.observe (pose v) (optic v.reg t)).1 2 j)

end Bells

open Bells

variable [OptNorm] [SecNorm] [Tidy] [Portal] [Loft] [Vapor] [Lit] [Beacon]
  [Tide] [Keys] [Bells]

class BellsOK : Prop where
  signal_zero : signal 0 = 0
  signal_lip {w w'} : Lifts w → Lifts w' → ∀ {p}, Price p (w - w') →
    Price (p - c 120) (signal w - signal w')
  sway_smul (t : K) (w) : Lifts w → sway (t • w) = t • sway w
  latch_zero (X) : latch 0 X = 0

  chime {v ext r w} : CanPlay v ext r w → Rung v ext r w
  arc {v ext r w} : (∀ t ∈ delta, CanPlay (v t) ext r (w t)) →
    Boat.Move v → Arc w →
    Arc (fun t => signal (w t)) ∧ Arc (fun t => sway (w t)) ∧
    Arc (fun t => latch (w t) (v t).x)

  axis {x : Ticket} : Lifts x.ctrl → Price 0 x.ctrl →
    Price (0.0001 * Jj) (sway x.ctrl - Pr.axis x)
  compare {w} : Lifts w → Price fee w →
    Price (fee + 0.0001 * Jj) (insertion w - fun i => press (w i) (chord i))

  shine {v : Boat} :
    v.Port (Loft.tray.trim (1 + a₁)) false (1 + a₁) →
    v.Near Lit.x.boat (2 * life) → Shine v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
