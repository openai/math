module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Return
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Balance

/-!
# The stage, in two lights

Here are entry points for assembled slit receipts. With them we will obtain

* `MainWind`, `MinusWind` fields, `Control`, `Renewal`;
* playback on the whole life (absolute residual).

We give the receipts to the measurement clients separately from
the rest of the record (pose, gate legality, bookings in effect,
packet ties, use of final waiver, and so on). The tuning itself,
through all its bills and moves, won't require a live game or an
era witness already.

We use `Fax` payload, a column type in which we have not only
inexpensive point evaluations but also joint almost-internality.
On each Main update chord, the dot data is required to
integrate up to the primal data in this type. This is **before**
querying aperture time samples or sharp representatives.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField HarmonicTransfer Ports TwoRegionControl Repinning Set
open scoped FastCol

variable [Scale] [p : Params]

open CapsuleExposure (Fax)

/-!
## Emission on a screen

When taking an aperture reading at a *sharp* time, just pick
a representative slot instant. Independence of choice will
sometimes matter (in particular for primal tickets, and on the
late slits), but the selected value, consistent for all probes
at that slot time, suffices to define the tuning readout.

We can even read at the sharp endpoint: pick a representative
before the endpoint.
-/

abbrev Tick := Hyper ℝ
abbrev Screen := Tick → AsymptoticVector3 → AsymptoticVector3

def screen (f : CapsuleExposure.Fax.X) : Screen :=
  fun t => SolX.evalLift (SmTime.trace f t)

abbrev spent : Set 𝓡 := Icc 0 Slot.last

def shown (t : 𝓡) : Tick :=
  Classical.epsilon (fun s => s ∈ Age.life ∧ s.col = t)

/-- A sharp wind by choice of representative. For negative times,
use time zero; beyond slot end, leave unspecified. -/
def land (f : CapsuleExposure.Fax.X) : Wind :=
  fun t => screen f (shown (max 0 t))

/-!
## Apertures, early wind

An emission field is inspected
* on the apertures; `send` and `receive` at the `out` and `inn`
  samples respectively;
* also, in clips. The overall observation demand at an instant is the
  `PressureFeedback.Repinning.watch`.

When charging errors sharply we need only inspect aperture time `t`
through `PressureFeedback.Ports.calm`. This time is the slot producing the output
(the *child* slot for the interior aperture). A marker time `m`
distinguishes an early testing window, still within the region of
very slow outer emission, from a late window. For the interior aperture
*all* `t` through calm use late samples.

Boundary margins can all be quite narrow.
-/

def out (b : Wind) : Wind := fun t x => b t (sendAt x)
def inn (b : Wind) : Wind := fun t x => b (Slot.phi t) (receiveAt (Slot.phi t) x)

abbrev edge := (tier 300.3)⁻¹

def early (m : 𝓡) : Set 𝓡 :=
  {t | t ∈ calm ∧ Fringe edge t m}

def late (m : 𝓡) : Set 𝓡 :=
  {t | t ∈ calm ∧ Fringe edge m t}

omit [Scale] in
theorem edge_pos : 0 < edge := inv_pos.mpr (Real.exp_pos _)

omit [Scale] in
theorem edge_le : edge ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_exp (p.B_pos _).le)

theorem early_rep (m) : OpenRep (early m) :=
  calm_openRep.inter (Fringe.openRep_left edge_pos _)

theorem late_rep (m) : OpenRep (late m) :=
  calm_openRep.inter (Fringe.openRep_right edge_pos _)

/-- Through the early window `m`, outer samples are smooth with ample
analytic widths *before* repricing. Time direction only.
-/
def Wide (m : 𝓡) (b : Wind) : Prop :=
  ∀ x ∈ VJet.cshell,
    RegularOn (fun t => out b t x) (early m) ∧
    ∃ A : ℝ, ∀ t ∈ early m, JetBound {v | ‖v‖ ≤ edge} (fun t => out b t x) t A

variable [Return.Baseline]

/-- Admissible emissions. Origin and coupon predictions will enjoy all
of this, with no reference to aperture accuracy itself. -/
structure Clear (m : 𝓡) (b : Wind) : Prop where
  visible : Visible b
  recorded : ∃ A, Repinning.Small (emit b).2.2 A
  niOut : NearlyInternalOn (Function.uncurry (out b)) (calm ×ˢ VJet.cshell)
  niInn : NearlyInternalOn (Function.uncurry (inn b)) (calm ×ˢ VJet.cball)
  mute {t} : t ∈ calm → t ≤ startup → EqOn (out b t) 0 VJet.cshell
  wide : Wide m b

/-- Wind quietly begins (pre-wake). -/
def Quiet (b : Wind) (A : ℝ) : Prop :=
  ∀ t ∈ calm, t ≤ 0.18 → ∀ x ∈ watch t, ‖b t x‖ ≤ A

/-!
## Post wake, late assays

In charging the main chamber we will use its velocity accuracy
on the post-activation watched points, and, on late slits, also
sharp analytic error estimates with slopes, using the marker
`m` from the early inspections. We state exactly what is needed
here, generically whether inspecting a primal or dot emission.
-/

/-- Through wake, actual prefix inspected on the same probes.
An absolute bound; the measurement cost needs it in
combination with a quiet predicted wind. -/
def Soft (f : Fax.X) (A : ℝ) : Prop :=
  ∀ t ∈ Ico (0 : Tick) 0.18, ∀ x ∈ watch t.col, ‖screen f t x‖ ≤ A

/-- Plain post-activation velocity comparison on observation points. -/
def Post (f : Fax.X) (target : Wind) (A : ℝ) : Prop :=
  ∀ t ∈ Ico (0.18 : Tick) Age.last, ∀ x ∈ watch t.col,
    ‖screen f t x - target t.col x‖ ≤ A

open MovingDomain

/-- Analytic slit estimate at a center, with slopes. For the
inside test the derivative is that in *child* time, of the
already-recentered signal. -/
def Focus (d : Dial) (u : 𝓡) (f : 𝓡 → AsymptoticVector3) (A : ℝ) : Prop :=
  ∀ w ∈ d.width u,
    Fare (fun z => f (u + z • w)) A ∧
    Fare (fun z => deriv f (u + z • w)) A

structure Sharp (d : Ports.Dial) (m : 𝓡) (e : Wind) (A : ℝ) : Prop where
  outside : ∀ t ∈ late m, ∀ x ∈ VJet.cshell, Focus d t (fun s => out e s x) A
  inside : ∀ t ∈ calm, ∀ x ∈ VJet.cball, Focus d t (fun s => inn e s x) A

/-- Descent in the late part of the slot. Only tested on observations.
Any representative from before the suffix endpoint is allowed. -/
def ComesDown (m : 𝓡) (f : Fax.X) (b : Wind) : Prop :=
  ∀ t ∈ Ico (0.18 : Tick) Age.last, Fringe edge m t.col →
    EqOn (screen f t) (b t.col) (watch t.col)

def Late (d : Ports.Dial) (m : 𝓡) (f : Fax.X) (target : Wind) (A : ℝ) : Prop :=
  ∃ b, ComesDown m f b ∧ Sharp d m (b - target) A

/-- Joint Lipschitz through suffix. Only needed for the final waiver. -/
def FinalLip (m : 𝓡) (f : Fax.X) : Prop :=
  ∃ b, ComesDown m f b ∧
    ∀ ⦃t s x y⦄, t ∈ Icc 1 Slot.last → s ∈ Icc 1 Slot.last →
      x ∈ watch t → y ∈ watch s →
      ‖b t x - b s y‖ ≤ tier 1001 * max ‖t - s‖ ‖x - y‖

/-- A whole-day velocity receipt. Either primal at the origin
or dot at an admitted ticket. -/
structure ClearDay (d : Ports.Dial) (m : 𝓡) (f : Fax.X) (target : Wind)
    (A : ℝ) : Prop where
  soft : Soft f A
  post : Post f target A
  late : Late d m f target A

/-! ## Transition from the early readings -/

/-- Through the early assessment, combine pre/post wake contributions
*before* asking for time analyticity and descent. -/
def Dawn (m : 𝓡) (f : Fax.X) : Prop :=
  ∃ b : Wind, Wide m b ∧
    (∀ t ∈ early m, t ≤ startup → EqOn (out b t) 0 VJet.cshell) ∧
    (∀ t ∈ Age.life, t.col ∈ early m →
       EqOn (screen f t) (b t.col) (watch t.col))

/-- Early sharp field and suffix endpoint Lip.
Of `FinalLip` we use only `ComesDown` in tuning itself. -/
structure Lit (m : 𝓡) (f : Fax.X) : Prop where
  dawn : Dawn m f
  endures : FinalLip m f

/-! ## Light on stage -/

open Coupon

/-- Placeholder for the marker time used
between the early and late assays. -/
class Marker where level : 𝓡

variable [Width]

/-- Main Fax, primal and dot. -/
class Sun [Coupon] where
  program : Address → Fax.X
  push : Address → Code → Fax.X

/-- Minus Fax, for booked tickets. -/
class Moon where program : Address → Fax.X

variable [Marker]

open Marker

/-- Ticket marker suitability. -/
class Verge : Prop where
  range : level ∈ Icc 0.181 0.5

variable [Coupon]

/-- Predicted aperture emissions. -/
class Horizon : Prop where
  state : Clear level forecast
  column (c) : Clear level (estimate c)
  soft : Quiet forecast (error 970)
  dot (c) : Quiet (estimate c) (error 972)

variable [Coins]

/-! ### Main -/

section
variable [Sun]

open Sun

def streak (x : Address) (c : Code) (s : 𝓡) : 𝓡 → Fax.X :=
  fun a => push (shift x c (a * s)) c

structure Trail (x : Address) (c : Code) (s : 𝓡) : Prop where
  ni : NearlyInternalOn (streak x c s) (Icc 0 1)
  integrates :
    program (shift x c s) - program x = s • intervalIntegral 0 1 (streak x c s)

class Sunlight : Prop where
  play {x} : Ready x → Lit level (program x)
  compare : ClearDay dial level (program origin) forecast (error 970)
  dot (c) {x} :
    Ready x → ClearDay dial level (push x c) (estimate c) (error 972)
  unfolds (c) {x s} : Ready x → ‖s‖ ≤ first → Trail x c s

/-- The actual measurement is regular in clips (not necessarily
at the diagnostic budget yet). -/
class Sunprints : Prop where
  recorded {x} : Ready x → ∃ A, Repinning.Small (emit (land (program x))).2.2 A

class MainProjection [MainWind] : Prop where
  source (x) : MainWind.get x = land (program x)
  light {x} : Ready x → ∀ t ∈ Age.life,
    EqOn (screen (Sun.program x) t) (MainWind.get x t.col) (watch t.col)

end

/-! ### Minus -/

variable [Moon]

open Moon

variable [Repinning.Base] [MainWind] [Evening]

class Moonlight : Prop where
  dawn {x} : Bookable x → Dawn level (program x)
  off {x} : Bookable x → EqOn (screen (program x)) 0 (Ici 0.055)
  norm {x} : Bookable x → ‖program x‖ ≤ vt (-0.992)
  diff {x y δ} : Bookable x → Bookable y → 0 < δ →
    Repinning.Small (readout y - readout x) δ →
    ‖program y - program x‖ ≤ vt (-0.0201) * δ

class MinusProjection [MinusWind] : Prop where
  source (x) : MinusWind.get x = land (program x)
  light {x} : Bookable x → ∀ t ∈ Age.life,
    EqOn (screen (Moon.program x) t) (MinusWind.get x t.col) (watch t.col)

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
