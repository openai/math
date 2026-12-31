module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Dial
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
public import OAI.Analysis.Harmonic.SolidHarmonic.Moments


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set TwoRegionControl
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Observations

From a slot's self-field (a velocity) we read regular (inward) and
exterior (outward) ports plus a diagnostic clip for the return.

Both port readers use `radius` (in slot units for send, child units
for receive), normalized at `Rc`, for the raw ports (frame boost
separate). The warp is on the exterior history when read in child
transfer, not on these readers.
-/

section
open Slot Return

/-- Common reading radius. -/
abbrev radius := Rc / cpowN (p.S 1170)

/-- Observation point for the outward shell. -/
def sendAt (x : AsymptoticVector3) := radius • x

/-- Inward observation point in parent spatial coordinates (x in unit ball).
`t` is *parent* slot time. -/
def receiveAt (t : 𝓡) (x : AsymptoticVector3) := center t + (radius / Nscl) • x

/-- Exterior reader. -/
def send (b : AsymptoticVector3 → AsymptoticVector3) : Jet :=
  VJet.cout highPort radius Rc b

/-- Inward reader. -/
def receive (t : 𝓡) (b : AsymptoticVector3 → AsymptoticVector3) : Jet :=
  Nscl⁻¹ • VJet.cin highPort (radius / Nscl) rStar (fun x => b (center t + x))

/-- Cavity emission from projected compact momentum in physical coordinates,
in child normalization. -/
def ping (t : 𝓡) (m : AsymptoticVector3 → AsymptoticVector3) := receive t (NearlyInternal.cLeray m)

/-- The padding width for diagnosis. -/
abbrev pad := (fee 267)⁻¹

/-- Side field (in side units), parent velocity on the parent buffer,
child velocity in analogous child buffer. -/
abbrev Clip := Wind × Wind × Wind

/-- Slicewise readability at all needed times. -/
structure Visible (b : Wind) : Prop where
  send : ∀ t ∈ hours, NearlyInternalOn (b t ∘ sendAt) VJet.cshell
  receive : ∀ t ∈ phi '' hours, NearlyInternalOn (b t ∘ receiveAt t) VJet.cball

variable [Baseline]

def parentPad (t) := tube coveBall pad (Baseline.chart.parent t)
def childPad (t) := tube coveBall pad (Baseline.chart.child t)

/-- All observation points at this time. The child leg of the clip
uses no self-field; we read both ports and (for clips) the
side ball and a buffer around the baseline parent leg. -/
def watch (t : 𝓡) : Set AsymptoticVector3 :=
  {x |
    x ∈ sendAt '' VJet.cshell ∨
    (t ∈ phi '' hours ∧ x ∈ receiveAt t '' VJet.cball) ∨
    (t ∈ swTime ∧ x ∈ ofSide '' swBall) ∨
    (t ∈ parentTimes ∧ x ∈ parentPad t)}

/-- Agrees throughout watch. -/
def Same (b b' : Wind) : Prop :=
  ∀ t ∈ hours, EqOn (b t) (b' t) (watch t)

def trimWind (I : Set 𝓡) (D : 𝓡 → Set AsymptoticVector3) (b : Wind) : Wind :=
  I.indicator fun t => (D t).indicator (b t)

/-- Cut to the clip measurement domains. -/
def Clip.trim (c : Clip) : Clip :=
  (trimWind swTime (fun _ => swBall) c.1, trimWind parentTimes parentPad c.2.1,
    trimWind childTimes childPad c.2.2)

/-- Small clips (trim not required). -/
structure Small (c : Clip) (A : ℝ) : Prop where
  side : Sound swTime (fun _ => swBall) 1 A c.1
  parent : Sound parentTimes parentPad pad A c.2.1
  child : Sound childTimes childPad pad A c.2.2

/-- A safe physical source point (outside all watch regions that time).
In particular its distance to the whole side ball is the side scale. -/
structure Safe (t : 𝓡) (y : AsymptoticVector3) : Prop where
  here : ‖y‖ ≤ 1
  cavity : t ∈ phi '' hours ∨ 1 ≤ t → ‖rStar‖ ≤ ‖y - center t‖
  away : t ∈ parentTimes → y ∉ parentPad t

/-- Plot test for emission via observation points. -/
structure Peered (b : 𝓡 → Wind) : Prop where
  visible : ∀ z, ‖z‖ < 1 → Visible (b z)
  disc : ∀ t ∈ hours, ∀ x ∈ watch t, Disc (fun z => b z t x)

end

/-! ## Balances

Charges are clipped by trimming, for convenience of engines.
Use the same type `Pack` both for a demand and for a response.

Omitting trimming, the convention is as follows. For a demand
$(r,e_h,e_j,e_D)$ and a velocity change $b$, we want to issue
a response $(r,h,j,d)$. Think of $r$ as living only in short windows
in minus and plus, and $h=r$ on the pin. The force seen in the
layer equation uses the **effective** regular history $h-r$ instead;
the payload $h$ itself is used in ports and in diagnosing the return.

Writing $T,S$ for inward and outward transfer of port histories:
$$
 h=T(h)+b_{in}+e_h,
 \quad
 j=S(j)+b_{out}+e_j,
 \quad
 d=\text{diagnose}(h,b)+e_D.
$$
Thus if `a` is the measured emission from $b$, write this response
condition (including pin satisfied) as
`Redeems dial (r,h,j,d) (a + (eH,eJ,eD))`.
There is no frame boost term; this is change accounting.

This says nothing about correctness of the pin demand itself.
-/

/-- Port pair with diagnostic. -/
abbrev Bill := Line × Line × Clip

/-- Re-pin, ports, diagnostic. Used for demands and responses. -/
abbrev Pack := Line × Bill

namespace Pack
variable (x : Pack)
abbrev r := x.1
abbrev bill := x.2
abbrev h := x.2.1
abbrev j := x.2.2.1
abbrev clip := x.2.2.2

/-- Effective increment. -/
def effective := x.h - x.r
def incident := Ports.incident x.effective x.j
end Pack

/-- Requested-pin support. -/
def Repin (r : Line) : Prop :=
  Function.support r ⊆ Ioo tEnter tUnpack ∪ Ioo tReset tBack

/-- Re-pin satisfied (the station regular increment fulfills the
re-pin request on the pin domain). -/
def Pin (D : Dial) (x : Pack) : Prop := EqOn x.h x.r D.pin

variable [Return.Baseline]

def Bill.trim (b : Bill) : Bill :=
  (hours.indicator b.1, hours.indicator b.2.1, Clip.trim b.2.2)

/-- Contribution to diagnosis from regular port. -/
def regClip (h : Line) : Clip :=
  (0, fun t => Slot.regField (h t), fun t => Slot.regField (h t))

/-- Express in side units. -/
def side (b : Wind) : Wind :=
  fun t x => rSide⁻¹ • b t (ofSide x)

/-- Combined diagnostic. -/
def diagnose (h : Line) (b : Wind) : Clip :=
  Clip.trim (regClip h + (side b, b, 0))

/-- Readout of a source field. -/
def emit (b : Wind) : Bill :=
  Bill.trim (fun s => receive (Slot.phi s) (b (Slot.phi s)),
    fun t => send (b t),
    side b, b, 0)

/-- Total bill a pack would redeem, not counting pin.
Subtraction outside readout sets is moot for trimmed callers. -/
def request (x : Pack) : Bill :=
  x.bill - Bill.trim (inward x.h, outward x.j, regClip x.h)

/-- Pays the bill and satisfies pin. -/
structure Redeems (D : Dial) (x : Pack) (b : Bill) : Prop where
  pin : Pin D x
  request_eq : request x = b

/-! ## Mixed fees

Cut to zero off the measurement domains. Also use pointwise analytic
plots in these coordinates.
-/

open MovingDomain

structure PinFee (d : Dial) (r : Line) (A : ℝ) : Prop where
  repin : Repin r
  hist : Hist2 d.clock r A

/-- Bill fee: port Hist rate and diagnostic rate. -/
structure Charge (d : Dial) (b : Bill) (P D : ℝ) : Prop where
  trim : b.trim = b
  h : PathExtensionBound d.clock b.1 P
  j : PathExtensionBound d.clock b.2.1 P
  mute : Mute b.2.1 startup
  small : Small b.2.2 D

/-- Station fee: pin rate and bill rates. -/
structure Fee (d : Dial) (x : Pack) (S P D : ℝ) : Prop where
  r : PinFee d x.r S
  bill : Charge d x.bill P D

/-- Uniform-rate bill fee. -/
abbrev Cash (d : Dial) (b : Bill) (A : ℝ) := Charge d b A A

/-- Station absolutely small. -/
abbrev Cheap (d : Dial) (x : Pack) :=
  Fee d x (Return.fee 302)⁻¹ (Return.fee 302)⁻¹ (Return.fee 302)⁻¹

structure Bill.Plot (b : 𝓡 → Bill) : Prop where
  h (t) : Disc (fun z => (b z).1 t)
  j (t) : Disc (fun z => (b z).2.1 t)
  side (t y) : Disc (fun z => (b z).2.2.1 t y)
  parent (t y) : Disc (fun z => (b z).2.2.2.1 t y)
  child (t y) : Disc (fun z => (b z).2.2.2.2 t y)

structure Pack.Plot (x : 𝓡 → Pack) : Prop where
  r (t) : Disc (fun z => (x z).r t)
  bill : Bill.Plot (fun z => (x z).bill)

/-! ## Absolute residence

Reference: paper II lifted aperture; read with the present
convention for `emit`. Track increments but keep both self-fields
themselves available. Re-pin responds to diagnostic *changes*:
thus the diagnostic used to calculate the pin need not itself
be exact. There can be static biases, also in absolute port
balances, which we don't correct during an iteration.
-/

/-- Base aperture data, and how to repin given diagnostic increments. -/
class Base where
  regular : Line
  effective : Line
  outgoing : Line
  source : Wind
  repin : Clip → Line

variable [Base]

namespace Pack

/-- Absolute regular history. -/
def H (x : Pack) := Base.regular + x.h

/-- The one used for evolution. -/
def model (x : Pack) := Base.effective + x.effective

/-- Absolute exterior history. -/
def J (x : Pack) := Base.outgoing + x.j

/-- Incident for the actual Y evolution (except a shorter launch uses
a different fixed pulse, until the gate). -/
def ambient (x : Pack) := Ports.incident x.model x.J

/-- Absolute repinning. -/
def Pinned (x : Pack) : Prop := x.r = Base.repin x.clip

end Pack

/-- Balance the change of self-field entirely, leaving no bill. -/
def Balanced (D : Dial) (x : Pack) (b : Wind) : Prop :=
  Redeems D x (emit b - emit Base.source)

/-- Resident pose, balanced absolutely with a specified source field. -/
structure Resident (d : Dial) (x : Pack) (b : Wind) : Prop where
  cheap : Cheap d x
  pinned : x.Pinned
  visible : Visible b
  balanced : Balanced d x b

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
