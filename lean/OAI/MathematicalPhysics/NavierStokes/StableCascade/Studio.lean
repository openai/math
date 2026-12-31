module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Light
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Passport

/-!
# The Main studio

Once admitted through wand, we can already run Writer on a
trial ignition. Its partner in a ticket is an aperture pack.
These suffice to produce the whole Main Fax, including
through activation. Likewise the Fax dot, by composing pushes.

We can rely on a postactivation receipt (`Cohort`) when decoding in
this trial studio: we will have its prerequisites including `Taps`.
See Daylight for the analysis and Entry to set up the studio.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField CapsuleExposure Activation WakeConstruction
open scoped FastCol

variable [Scale] [Params] [Width]

/-- Main through wand, before inserting ignition choice. -/
class Studio where
  enter : Fax.X
  flash : Fax.X
  wand : (Qty .data).X

variable [Studio] [Screens] [Palette]
open Studio

/-! ## Greeting

What we need of the Studio to use the trial chamber. No laws
of console dials, firmware, trip linkage etc.

In particular the greeting earns its *actual* prior emissions as
terms to be included also in the total reports and the GT book;
we do not use a simplified hall for the greeting.

The first two fields describe exactly an `Aura.Pair`; we spell them
out so as not to import the compiler.
-/

class Greeting [Gates] : Prop where
  entered : ∃ k, (Gates.enter .early).Ok (sunrise, k) ∧
    (Gates.enter .early).out (sunrise, k) = enter
  flashed : ∃ s k, (Gates.flash .early s).Ok (sunrise, k) ∧
    (Gates.flash .early s).out (sunrise, k) = flash
  waved : (Gates.wand Palette.bits).Ok (sunrise, flash)
  emblem : (Gates.wand Palette.bits).out (sunrise, flash) = wand

/-! ## Running trials -/

namespace Studio

def ink (x : Address) : CapsuleExposure.Sky.X × (Qty .data).X × Ignition :=
  (sunrise, wand, x.2)

def swatch (x) := Palette.run.out (ink x)

def page (x) := enter + flash + (swatch x).1

variable [Coupon] [Coins]

def tint (x) (c) := Palette.run.push (ink x) (0, 0, Coins.bid c)

variable [Repinning.Base] [AmbientField.StageMaps]

def fill (x) := ((swatch x).2, env x.1)

def fillDot (x) (c) := ((tint x c).2, envDot x.1 c)

variable [Engine]

def live (x) := page x + Engine.run.out (fill x)
def liveDot (x) (c) := (tint x c).1 + Engine.run.push (fill x) (fillDot x c)

/-- Everything ready to offer the studio emissions as a Sun. -/
class Opened : Prop where
  inked {x} : Ready x → Palette.run.Ok (ink x)
  filled {x} : Ready x → Engine.run.Ok (fill x)

/-- Bind both value and variation. -/
class Offering [Sun] : Prop where
  main : Sun.program = live
  dot : Sun.push = liveDot

end Studio

end StableCascade.ReturnCalibration

/-!
## Postactivation receipt

Paper IV RC; slits for trial aperture tickets.

The cohort for charging here contains **all** admitted raw memories
at the address (and dotted memories in direction of a coupon).
Activation in the specific studio is one application.

The measurement in this assay starts strictly with the Main restart:
no early optics, stitching or time-smoothness across activation
is implied.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField ReturnCalibration Coupon Marker
open scoped FastCol

variable [Scale] [Params] [Width] [Coupon] [Coins] [Screens] [Script]

/-- A dose in stock. -/
class Taps : Prop where
  exists_dose : ∃ c m, Dose (Coins.bid c) m

variable [Marker] [HarmonicTransfer.Return.Baseline] [Repinning.Base] [AmbientField.StageMaps] [Engine]

class Cohort : Prop where
  ok {x M} : Ready x → Awake x.2 M → Engine.run.Ok (M, env x.1)
  view {x M} : Ready x → Awake x.2 M →
    let f := Engine.run.out (M, env x.1)
    Post f forecast (error 972) ∧ FinalLip level f
  center {M} : Ready origin → Awake Coins.ideal M →
    let f := Engine.run.out (M, env ideal)
    Post f forecast (error 970) ∧ Late dial level f forecast (error 970)
  coupon {x M m} (c) : Ready x → Awake x.2 M → Dose (Coins.bid c) m →
    let g := Engine.run.push (M, env x.1) (m, envDot x.1 c)
    Post g (estimate c) (error 972) ∧ Late dial level g (estimate c) (error 972)

end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
