module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Cradle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Service
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Moors
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition

/-!
# Clearing room in the aperture

The main-chamber seal D secures its high region. Readouts of its exterior
field need velocity access outside: in particular all along a ferry trip.
We will need room for perturbations as well; we give buffers to allow
evaluating posed and literal points.

Here we define clearance of the unposed, asymptotic points.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Airspace

open StableCascade Analysis.AsymptoticField Set Metric
open scoped FastCol

section

variable [Scale] [Params] [Guard.Rooms]

/-- In the aperture; outside D (during D times). -/
def space (t : 𝓡) : Set AsymptoticVector3 :=
  {x | ‖x‖ < ‖Rc‖ ∧ (t ∈ Guard.dSpan → Guard.Rooms.d t x = 0)}

/-- Room out to the [267] inverse-width; room out to unit radius before reset. -/
structure Clear (t : 𝓡) (x : AsymptoticVector3) : Prop where
  center : x ∈ space t
  mobile : closedBall x (Guard.micro 267) ⊆ space t
  extra : t ≤ TwoRegionControl.tReset → closedBall x 1 ⊆ space t

/-!
## Clearance of observation points

The send/receive port regions, the side aperture, and the return leg,
as gauged by the port readings and diagnostic buffers.
-/

class Lane [Return.Baseline] : Prop where
  watch {t x} : x ∈ Repinning.watch t → Clear t x
  shell {t x} : t ≤ TwoRegionControl.tBack → ‖Guard.dRad‖ < ‖x‖ → ‖x‖ < ‖Rc‖ → Clear t x
  pocket {t x} : t ∈ Return.parentTimes → x ∈ Repinning.parentPad t →
    ‖Guard.Rooms.e t x - 1‖ < 1

open PacketTravel

/-!
## Clearance of ferry trips

We make no claim that incoming points would be clear arriving into the
main chamber at its start. During that chamber's lifetime the *outgoing*
trip is the relevant one. Its terminal sites are also in the high pocket.
-/

structure Released (T : Tickets) : Prop where
  clear (i) {s} (hs : s ∈ abroad (some i)) {t} (ht : t ∈ Leg.issue.full) :
    Clear t.col ((T.side .issue i).pos t s)
  endpt (i) {s} (hs : s ∈ abroad (some i))
      {x} (hx : x ∈ closedBall ((T.side .issue i).pos 1 s) (Guard.micro 267)) :
    ‖Guard.Rooms.e 1 x - 1‖ < 1

class Permit [Reservation] : Prop where
  released : Released Reservation.tickets

/-!
## Clearing a booking

Whenever chosen according to a diagnostic close to baseline, the outgoing
side trips have clearance. Used when setting reservations.
-/

variable [Capacity] [Return.Baseline]

class Dispatch : Prop where
  release {T : Tickets} {u b v w c} :
    T.Sailed u b v w c → Return.ChartDist Return.Baseline.chart c Repinning.pad → Released T

end

section

variable [Scale] [Params]

/-!
## Choosing a velocity test region

And the shell inclusion seen without the D and baseline data.
-/

class SeaLaw [AssayBounds.Sea] [Guard.Rooms] : Prop where
  water (t) : AssayBounds.water t = space t.col

class Fairway [AssayBounds.Sea] : Prop where
  shell {t : Hyper ℝ} {x} :
    t.col ≤ TwoRegionControl.tBack → ‖Guard.dRad‖ < ‖x‖ → ‖x‖ < ‖Rc‖ → x ∈ AssayBounds.water t

end

theorem setSail : WStep (Guard.Rooms) (AssayBounds.Sea : SeaLaw) := by
  filter_upwards
  intros
  let sea : AssayBounds.Sea := ⟨fun t => space t.col⟩
  exact ⟨sea, ⟨fun _ => rfl⟩⟩

theorem fairway : WStep (Lane SeaLaw) (: Fairway) := by
  filter_upwards
  intros
  constructor
  intro t x ht h₁ h₂
  rw [SeaLaw.water]
  exact (Lane.shell ht h₁ h₂).center

end StableCascade.Airspace

end

end OAI.MathematicalPhysics.NavierStokes
