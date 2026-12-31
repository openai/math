module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeSensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy

/-!
# Actual station equations for synthesis

Part of the reflecting proof. See ADS `imech`, `isynth`.

On top of the satellite-divided packet gradient, first add the angular
compensation field. We also use multiplier columns. We solve time rows
via local pairings, and stress rows via cumulative torque through each
cut. Rows normalized so the leading system sees precisely the gas forcing
and the local stress.

Prescription of moments included: the aim is a simultaneous solve, at
one fixed choice of steering command profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Screen

variable [Request] [Design] [Block]

/-- Optional pilot is in range if supplied. -/
def Credible (p : Option Pilot) : Prop :=
  ∀ q, p = some q → q.Worthy

theorem Credible.none : Credible none := fun _ e => nomatch e

theorem Credible.some {q : Pilot} (h : q.Worthy) : Credible (some q)
  | _, rfl => h

/-- Both regular and screened station use no probes. -/
def helm : Option Pilot → Helm
  | none => .natural
  | some q => .plain q

theorem helm_pilot (p : Option Pilot) : (helm p).pilot = p := by cases p <;> rfl

theorem helm_marks (p : Option Pilot) : (helm p).marks = none := by cases p <;> rfl

namespace Sh
variable [Loom] [Loft] [Vapor]

def clockPair (x : Sh) (Y : Bank) (i : Site) : K :=
  budPair (x.lam i) (Y i) (Sheaf.rTime (x.u i) (x.X i))

/-- Single-site time condition. -/
def timeMap (x : Sh) (Y : Bank) (i : Site) : K :=
  if i = 0 then 0 else -x.Δ / (x.σ i * x.u i * gasSize) * x.clockPair Y i

def torquePair (x : Sh) (Y : Bank) (i : Site) : K :=
  budPair (x.lam i) (Y i) (Sheaf.rTurn axisZ (x.X i))

/-- Cumulative stress row. -/
def loadMap (x : Sh) (Y : Bank) (i : Site) : K :=
  if i = 0 then 0 else
    -x.Δ * x.gap i / (2 * x.u i) *
      ∫ᶻ j, (if j ≠ 0 ∧ j ≤ i then x.torquePair Y j else 0) ∂siteZ

variable [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish]

def G (x : Sh) (p : Option Pilot) : Bank := x.day.divG (helm p) x.lam

def sensor (x : Sh) : KS2 → K := x.day.divSensor x.lam

/-- Packet gradient with the angular compensation. -/
def split (x : Sh) (p : Option Pilot) : Bank :=
  x.G p + x.addCol x.g

/-- Actual equations with auxiliary columns. We use compensation in
the time test but take torques before compensation. -/
def act (p : Option Pilot) (x : Sh) : RResid where
  pack := x.split p + x.cols
  time := x.timeMap (x.split p)
  stress := x.loadMap (x.G p)
  moment := x.moment - Wish.target x.W x.g x.h
  sensor := x.sensor + x.U x.g 0

/-- Required solution at this stage. -/
structure Success (p : Option Pilot) (x : Sh) : Prop extends x.Settled where
  G : x.G p = 0
  sensor : x.sensor = 0

end Sh

variable [Loom] [Loft] [Vapor]
  [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish]

/-- Sufficiency of the equations with auxiliary columns. -/
class CloseLaw : Prop where
  success {p x} :
    Credible p → Sh.wallet Room.second.hi (0.001 * Jj) (x - Loft.o) →
    (∀ i, 0 ≤ x.lam i) →
    (∀ i, x.lam i ≠ 0 → Loft.room i = some .first ∨ Loft.room i = some .second) →
    Sh.act p x = 0 → x.Success p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
