module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Rigging

/-!
# From tip data to straight data

Two choices mark the interface with tip sharpening, at **different**
construction stages.

* Already at the tip layout, choose the castle and its initial play.
  The layout fixes enough geometry to budget an ample fixed horizontal
  radius. See `Hall`, `HallOK` (`Calendar`).
* Once tip shapes are fixed (depending even on upstream tilt), choose
  a base. See `Flight` and `FlightOK` here. Tip exit data now work as
  straight data for the corresponding tube.

See `TipArc` for both constructions, in particular the delicate
second choice (pilot arcs, using meridian trajectories).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind Tip

section
variable [Scale]

/-- Read the straight data directly from the tip exit. -/
def readStraight (d : Data) : Straight where
  b := d.b
  g x := (d.tag x).g
  a x := (d.tag x).a

theorem readStraight_plot {d} (hd : Data.Plot d) :
    Straight.Plot (fun z => readStraight (d z)) where
  b x := (hd x).fst
  g x := (hd x).snd.fst.apply 1
  a x := (hd x).snd.fst.apply 0

class Flight where
  base : Base

abbrev RTtube [Params] [Hall] [Flight] := Flight.base.tube Hall.root.final

class FlightOK [Params] [Hall] [Layout] [Pattern] [Flight] : Prop where
  radius : Flight.base.R = Hall.R
  nice : Flight.base.Nice
  good {d} : Data.Ready Tip.exit d → (readStraight d).Good RTtube

end

section
wvariable FlightOK HallOK

theorem FlightOK.occupied : Occupied Hall.root Hall.R Flight.base :=
  ⟨HallOK.castle, FlightOK.nice, FlightOK.radius.le⟩
end

wvariable AppointmentOK FlightOK

theorem booked : Appointment.booking.Good kit RTtube :=
  AppointmentOK.booked FlightOK.nice FlightOK.radius.le

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
