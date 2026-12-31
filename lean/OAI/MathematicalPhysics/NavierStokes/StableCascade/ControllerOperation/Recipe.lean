module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Hooks
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Transit
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload

/-!
# Activation recipes

When the hardware bits are fixed we have a recipe (`Bake`) written
entirely in chamber language for moving **actual** incoming batches
to **actual** outgoing ones, unlike the calibration protocol where
we keep pilot packets and signal levels separate.

At the Colombeau level. A key point is not to mix symbolics and
execution. We separate

* proving that Bake calls qualify on certain inputs and happen with
  certain price guarantees, and
* realization, where one may rely on the recipe's equations from
  the get-go.

Thus e.g. realization within the minus chamber can be quite independent
of mechanics like the choice of aliases in early calibration or
the private replay. The basic stability theorem `Reheat` ensures
this despite small differences on feeds: given a recipe bake (e.g.,
on a model playback), one can also bake at nearby inputs (e.g.,
from physical simulation), with nearby outputs.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ControllerOperation

open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport
open scoped FastCol

variable [Scale]

/-- A stage call (base only). -/
def Call {A B : VS} (a : A ⇝ B) (x : A.X) (y : B.X) : Prop :=
  a.Ok x ∧ a.out x = y

variable [Params] [Width]

/-- Charge each outgoing packet with a signal level. -/
abbrev send {d : Dock} (k : Crew) :
    (Qty k).X →L[𝓡] (Batch d k).X →L[𝓡] (Batch d k).X :=
  chad

/-! ## Minus chamber -/

namespace Minus

abbrev Inp := Fog ×ₚ SideQ .accept
abbrev Out := Fax ×ₚ SideQ .send ×ₚ Direct .send

/-- Wires in the Minus chamber. -/
structure Course where
  /-- `first`, `cast`, `last`: proxy reports, from Enter, Flash, Expose respectively. -/
  first : Fax.X
  cast : Fax.X
  last : Fax.X
  /-- Ingress readings (α to be used in restoration); chamber console. -/
  α : (Cup .late).X
  r : (Qty .mic).X
  q : (Qty .queue).X
  tray : (Tray .late).X
  dial : (Dial .late).X
  /-- Signals. -/
  e : (Qty .sign).X
  y : (Qty .mic).X
  u : (Qty .analog).X
  v : (Qty .analog).X
  x : (Qty .queue).X
  /-- Departures, still with pilots for queue and analog. -/
  side : (SideQ .send).X
  direct : (Direct .send).X

/-- Issue actual sent packets and total report. -/
def Course.serve (w : Course) : Out.X :=
  (w.first + w.cast + w.last,
   (w.side.1, send .queue w.x w.side.2),
   w.direct.1, send .analog w.v w.direct.2.1, w.direct.2.2)

open Gates Width

variable [Gates]

/-- Gate calls and charges for the recipe. -/
structure Fired (s : Tags .late) (i : Inp.X) (w : Course) : Prop where
  entrance : Call (enter .late) (i.1, i.2.1.2.2) w.first
  αL : Call (survey .late (.bank .late)) (i.1, w.first, i.2.1.1.1) w.α.1
  αE : Call (survey .late (.bank .early)) (i.1, w.first, i.2.1.1.2.1) w.α.2.1
  αD : Call (survey .late .data) (i.1, w.first, i.2.1.1.2.2) w.α.2.2
  restore : Call (flash .late s) (i.1, w.α) w.cast
  reading : Call (Gates.read .late .mic) (i.1, w.first, w.cast, i.2.1.2.1) w.r
  backlog : Call (Gates.read .late .queue) (i.1, w.first, w.cast, i.2.2) w.q
  gain : Call (tray .late) (i.1, w.cast) w.tray
  knob : Call (dial .late s.1) (i.1, w.cast) w.dial

  e : pigment panel w.dial.1 = w.e
  y : sound panel w.dial.1 w.tray.2.1 w.r = w.y
  u : command panel w.dial.1 w.y w.q = w.u
  v : thrust panel w.dial.1 w.tray.2.2 fullStatic w.u = w.v
  x : shift panel (w.y, w.u, w.q) = w.x

  sign : Call expose (i.1, w.e) (w.last, w.side.1.2.2)
  sideL :
    Call (mint .late (.bank .late) s.1) (i.1, w.cast, w.last) w.side.1.1.1
  sideE :
    Call (mint .late (.bank .early) s.2.1) (i.1, w.cast, w.last) w.side.1.1.2.1
  sideD :
    Call (mint .late .data s.2.2) (i.1, w.cast, w.last) w.side.1.1.2.2
  mic :
    Call (mint .late .mic (blank _)) (i.1, w.cast, w.last) w.side.1.2.1
  queue :
    Call (mint .late .queue (blank _)) (i.1, w.cast, w.last) w.side.2
  directE :
    Call (mint .early (.bank .early) s.2.1) (i.1, w.cast, w.last) w.direct.1.1
  directD :
    Call (mint .early .data s.2.2) (i.1, w.cast, w.last) w.direct.1.2
  analog :
    Call (mint .early .analog (blank _)) (i.1, w.cast, w.last) w.direct.2.1
  seed :
    Call (mint .early .seed (blank _)) (i.1, w.cast, w.last) w.direct.2.2

  actuator : ‖w.u‖ ≤ 1
  send_direct : ‖w.v‖ ≤ 1
  send_side : ‖w.x‖ ≤ 1

/-- Chamber calls of a single slot, at settings `s`. -/
def Bake (s : Tags .late) (i : Inp.X) (o : Out.X) : Prop :=
  ∃ w, Fired s i w ∧ w.serve = o

/-- Qualification is stable; response at nearby input stays close. -/
class Reheat : Prop where
  warm {s i o i' η} : Bake s i o → η ≤ (Budget.fee 950)⁻¹ → ‖i' - i‖ ≤ η →
    ∃ o', Bake s i' o' ∧ ‖o' - o‖ ≤ η * Budget.fee 942

end Minus

/-! ## Main chamber through the Writer -/

namespace Main

open Activation
variable [Screens]

abbrev Inp := Sky ×ₚ Direct .pass
abbrev Out := Fax ×ₚ Wake

/-- Wires in the Main chamber through the Writer. -/
structure Course where
  first : Fax.X
  cast : Fax.X
  last : Fax.X
  α : (Cup .early).X
  dial : (Dial .early).X
  a : (Qty .analog).X
  wand : (Qty .data).X
  z : WakeConstruction.Cue.X
  wake : Wake.X

def Course.serve (w : Course) : Out.X := (w.first + w.cast + w.last, w.wake)

open Gates Width

variable [Gates] [WakeConstruction.Palette]

/-- Gate calls for the recipe. -/
structure Fired (s : Tags .early) (i : Inp.X) (w : Course) : Prop where
  entrance : Call (enter .early) (i.1, i.2.2.2) w.first
  αE : Call (survey .early (.bank .early)) (i.1, w.first, i.2.1.1) w.α.1
  αD : Call (survey .early .data) (i.1, w.first, i.2.1.2) w.α.2
  restore : Call (flash .early s) (i.1, w.α) w.cast
  knob : Call (dial .early s.1) (i.1, w.cast) w.dial
  reading : Call (Gates.read .early .analog) (i.1, w.first, w.cast, i.2.2.1) w.a
  copy : Call (wand s.2) (i.1, w.cast) w.wand
  z : light panel w.dial.1 w.a = w.z
  write : Call WakeConstruction.Palette.run (i.1, w.wand, w.z) (w.last, w.wake)

/-- Chamber calls of a single slot, at settings `s`. -/
def Bake (s : Tags .early) (i : Inp.X) (o : Out.X) : Prop :=
  ∃ w, Fired s i w ∧ w.serve = o

/-- Qualification is stable; response at nearby input stays close. -/
class Reheat : Prop where
  warm {s i o i' η} : Bake s i o → η ≤ (Budget.fee 950)⁻¹ → ‖i' - i‖ ≤ η →
    ∃ o', Bake s i' o' ∧ ‖o' - o‖ ≤ η * Budget.fee 929.6

end Main
end StableCascade.ControllerOperation

end

end OAI.MathematicalPhysics.NavierStokes
