module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyCalendar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Wick
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Quote
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shell
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tension
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.LongAndShortItineraries

/-!
# E reserve: contracts

Paper III §§RO, RE. The first eleven slot positions of EP:
ordinary pulses, beacon apertures, the entire circle reserve.

With the journey plan in place:

1. Give the E wick (aperture design), before the banner.
2. After choosing the banner compatibly with this wick, realize
   a deployable island of layers in these slots. `Sold` is the
   coverage it must offer, suitable for any allowed plan.
3. With our particular plan, this yields `Ready`: startup bias
   within tolerance, and ability to serve the slow and fast
   actuator demands.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback NonlinearStack PolarPhase StressInverse Analysis.AsymptoticField MovingDomain
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Journey Material

variable [Scale] [p : Params] [Farm]

/-! ## Aperture design -/

class Garland where
  wick : ES → Wick K

export Garland (wick)

class WickOK [Garland] : Prop where
  tick (i) : (wick i).tick = .inl (.main i)
  good {b : Banner K 16} : b.W = yard 8 → EP.plan.Uses b →
    ∀ i, (wick i).Good b (embE i)

/-- Banner adopts the E aperture design. -/
class Hung [StageGeometry] [Garland] : Prop where
  uses (i : ES) : (wick i).Uses banner (embE i)

/-! ## Island and frame geometry -/

variable [StageGeometry]

abbrev cut : Node 16 := Stage.ghost.cut
def slots : Finset (Slot 16) := {i | i.succ ≤ cut}
def speed : ℝ := (pr 430) ^ 2 * pr 311.15

variable [Calendar]

class Circle where
  isle : Isle world 16

export Circle (isle)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

structure Deployment (u : Isle world 16) : Prop where
  start : u.start = 0
  base : u.base = A
  shore : u.shore = yard 6.05
  ready (s) : u.Ready (flag s) (pantry s) terms (p.B 330) cut
  geometry {x} : u.Legal banner cut x →
    Geo.Ghost.Quote (fun q => world.pathF q.2 (u.ref x cut) q.1)

/-! ## Sales

For billing, use stress scaled by the tension frequency squared.
So static (bias) delivery is compared, after scaling, with

* the foundational circles,
* plus the response to static pulse bills.

For an additional pulse order, we can sell its response by a
specified change in dials (at leading linear order; dial
increments in `sells` already incorporate that same scaling).
-/

section
variable [Plan]

/-- Wider temporal arc prices on the short journey for slow responses.
These will help in passing from value estimates to fares. -/
def WideFiled (f : AsymptoticVector3 → Pulse.Path) : Prop :=
  ∀ x ∈ Journey.W, MovingDomain.LineExtensionBound ⟨short.U, short.width false⟩ (f x) (pr 401)

/-- Long bill is priced. On the common suffix,
after the sync gate it agrees closely with the specified path. -/
structure Pays (f : Stress) (g : AsymptoticVector3 → Pulse.Path) : Prop where
  price : ∀ x ∈ Journey.W, ∀ t ∈ long.U, ∀ w ∈ long.width true t,
    Fare (fun z => f (t + z * w, x)) (pr 401 / long.depth t ^ 4)
  accuracy : ∀ x ∈ Journey.W, ∀ t ∈ common, gate ≤ t → ∀ w ∈ long.width true t,
    Fare (fun z => f (t + z * w, x) - g x (t + z * w)) (pr 320)⁻¹

def foundation (x : AsymptoticVector3) (t : 𝓡) :=
  (Tension.fund * gardenA x ^ 2) • short.circle x t

/-- The calendar uses the long journey. -/
class Tracks : Prop where
  U : world.U = long.U
  start : world.start = long.start
  anchor : ∀ x ∈ Journey.W, ∀ θ, ∀ t ∈ long.U, world.pathM (x, θ) A.1 t = long.F x t
  depth : Cadence.d₁ Cadence.nodeN = long.depth
  widths (s) : ∀ t ∈ long.U, (pantry s).ledger.clock.width t ⊆ long.width true t

variable [Circle]

class Sold : Prop where
  deployment : Deployment isle
  bias :
    Pays (Tension.freq ^ 2 • world.draw (isle.lot banner slots 0))
      (foundation + response false (fixedBill false))
  bias_extra : WideFiled (response false (fixedBill false))
  extra {v} : Allows false v → WideFiled (response false v)
  sells {k v} : Allows k v →
    ∃ x, banner.Affordable slots (fun _ => speed) x ∧
      Pays (world.draw (isle.returnLot banner slots x)) (response k v)

end

/-! ## Fulfilling demand -/

variable [Circle] [Slot.Stress] [Return.Baseline]
open Slot (tau)

class Ready : Prop where
  deployment : Deployment isle
  bias :
    let d := desk .ghost
    d.Rough (deviator ∘ (world.draw (isle.lot banner slots 0) - Slot.tau • d.circleS))
      Slot.tau Stage.ghost.radius
  slow {s S} : (desk s).Slow S →
    isle.Shell banner slots (desk s) (fun _ => speed) ((desk s).stress S)
  fast {s} : s ≠ .duo →
    ∃ m, (desk s).Masked m ∧ ∀ w, (desk s).Fast w →
      isle.Shell banner slots (desk s) (fun _ => speed) ((desk s).stress (broadcast m w))

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
