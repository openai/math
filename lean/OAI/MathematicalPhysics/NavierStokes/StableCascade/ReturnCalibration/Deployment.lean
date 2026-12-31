module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Light
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.RidingAtPoseIdentity
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Course
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Service
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Header

/-!
# Deployment

What we send on the excursions, the compatible return booking
we use for them, and the culmination in actual home deployment.
See Daylight, Itinerary and Era.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField StableCascade Ports TwoRegionControl Repinning Set
open scoped FastCol

variable [Scale] [p : Params]

/-!
## Light needed for excursions

`Sunfare`: in addition to the regularity of the travel source
we include the fact that it doesn't begin producing light prematurely.

`tour`, `stream`: trial air for any leg, and its wind. Itinerary
licenses this by gate plus renewal (variation of air seen on the
booking box of the atlas), at identity pose.
-/

section
open CascadeTransport PacketTravel

variable [Width] [Coupon] [Coins] [Sun]

class Sunfare : Prop where
  clear {x} : Ready x → AmbientField.Blend (Sun.program x)
  breeze {x} : Ready x → ‖Sun.program x‖ ≤ breezeCap
  before {x} : Ready x → EqOn (screen (Sun.program x)) 0 (Ico 0 0.13)

variable [Repinning.Base]

def tour (l : Leg) (x : Address) : (Air l).X :=
  pour l (post x.1) (Sun.program x)

def stream (l : Leg) (x : Address) :=
  wind l (tape (regular x.1)) (Sun.program x)

end

/-!
## Fixed booking for Side

Once an anchor clip has been chosen, invoke the chamber
booking service with its compatible return booking. One voyage
is used for the entire phase after storage, including all the
renewal estimates, then also all later plays.
-/

section
open Slot Transfer PacketTravel Return NominalLaunch

/-- Chart (CW aperture) and returns fixed with the reservation. -/
class Voyage where
  chart : Chart
  move : Wind

variable [Capacity] [Early] [Nominal] [Routes] [Commission]
  [Stress] [Event] [Baseline] [Repinning.Base] [Evening] [Voyage]

abbrev harbor := book Evening.stored

abbrev orders := issueWave Evening.stored Voyage.chart

/-- Course and compatible booking. -/
class SetSail [Reservation] : Prop where
  course : Course Evening.stored Voyage.chart
  velocity : Reservation.tickets.Sailed orders harbor.1 harbor.2.1 harbor.2.2 Voyage.chart
  aperture : Reservation.tickets.Aperture Voyage.move
  sweep : Sweep orders plans Routes.ramps harbor.1 Voyage.move

end

/-!
## At noon

Relation of the issued home address and faxes to the world play.
-/

variable [Width] [Activation.Screens] [Coupon] [Home] [Sun] [Moon]

open RegularStages

/-- The issued program in person. -/
class AtNoon [Epoch] : Prop where
  main : Epoch.film.main.val = Sun.program Home.address
  minus : Epoch.film.minus.val = Moon.program Home.address
  z : Epoch.film.z.val = Home.address.2
  fog : Epoch.film.fog.val = 0
  clear : Epoch.film.sky.val = sunrise

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
