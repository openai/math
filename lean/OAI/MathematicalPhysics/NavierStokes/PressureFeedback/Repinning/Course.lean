module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.LiftOfSolution
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input

/-! # Return course

Repinning gives a precise command difference (`match_eq`). On the
portion of pin in `[tEnter,tBack]`, a resident with that clip
thus plays the course command up to a high-degree baseline
bias (`held`), tiny after resizing. For actual bookings we use
`book`, fields billed at perturbations from the diagnostic
**of the baseline chart** (not of the high ports). Thus the
same bias accounts also for the regular port discrepancy in raw
diagnostic velocities (`offset`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol

variable [Scale] [p : Params]

open Transfer TwoRegionControl Slot Return

/-- Billing bias, much smaller than firmware needs. -/
abbrev bias := (fee 1007)⁻¹

/-- Main narrow radius. -/
abbrev narrow := cpowN (Ex.Rc / 2)

/-- Minus room radius. -/
abbrev alcove := Rc / power 1048

/-- Resize a regular port to radius R. -/
def resize (R : 𝓡) := VJet.cscale (d := highPort) (R / Rc)

variable [Capacity] [Nominal] [Commission] [Stress] [Event]

def book (c : Clip) : Clip :=
  (Event.wind, combo + regular, regular) + c

def issueWave (c : Clip) (a : Chart) : Program.Wave Capacity.degree :=
  Commission.rule.respond (book c).1 (Commission.rule.recode a.inverse)

variable [Baseline] [Base]

/-- Command ordered by the baseline return. -/
def order := Commission.rule.respond Event.wind Event.anchor

/-- Through-minus-and-plus command. -/
structure Course (c : Clip) (a : Chart) : Prop where
  breeze : Breeze (book c).1
  diagnoses : Diagnoses (fee 269) Nominal.shore (book c).2.1 (book c).2.2 a
  near : ChartDist Baseline.chart a pad
  box : Commission.rule.recode a.inverse ∈ anchorBox
  match_eq (t) : Base.repin c t = VJet.ccut highPort (issueWave c a t - order t)
  /-- `Pack.H` formula on pin within the booking interval. -/
  held : EqOn (Base.regular + Base.repin c)
    (fun t => VJet.ccut highPort (issueWave c a t) + gap t) (Icc tEnter tBack)

class Courses : Prop where
  issue {c} : Small c (fee 302)⁻¹ → ∃ a, Course c a
  tiny {t} (ht : t ∈ hours) {R} (hR : ‖R‖ ≤ ‖alcove‖) :
    ‖resize R (gap t)‖ ≤ bias
  offset : Small (diagnose Base.regular Base.source - book 0) bias
  raw : ∀ t ∈ swTime, EqOn (Event.wind t) (side Base.source t) swBall

open NominalLaunch MovingDomain
variable [Early]

/-- Matching the transfer baseline. -/
class Receipt : Prop where
  regular : Base.regular = payload
  effective : Base.effective = Transfer.effective plans.main
  outgoing : Base.outgoing = Transfer.outgoing
  source : Base.source = Transfer.source

/-! ## Absolute port bias

Use the lifted outward convention (read after warp, issue
unwarped) and include the frame boost on the inward read.
At this aperture, the baseline already agrees with its port
outputs within very high accuracy even on regular and singular
ports simultaneously.
-/

/-- Baseline absolute through one closed slot. -/
class Biases : Prop where
  inward : ∀ t ∈ Icc 0 last,
    ‖receive (phi t) (Base.source (phi t)) +
      receive (phi t) (fun _ => boost) +
      Ports.inward Base.regular t - Base.regular t‖ ≤ (Return.fee 1030)⁻¹
  outward : ∀ t ∈ Icc 0 last,
    ‖send (Base.source t) + Ports.outward Base.outgoing t - Base.outgoing t‖ ≤
      (Return.fee 1030)⁻¹

/-! ## Narrow clearance

Through the full main history the suppression estimates have the
same sharp temporal rates (including derivative). Only the high
gap part of the suppression reaches dense late levels; extract
the smallness before any derivative loss, directly on history.
Repinning suppression on plus is used even for normalized trials,
though we can restrict the normalization away from firmware-tiny
scales.
-/

/-- Suppression with exact history price through main and after.
Traces extend to the whole price window. -/
def Hazy (d : Dial) (h : Line) : Prop :=
  ∃ w, PathExtensionBound d.clock w bias ∧ EqOn w (fun t => resize narrow (h t)) (hours ∩ Ici 0.11)

/-- Full bill estimates at a resident. -/
structure Air (d : Dial) (x : Pack) : Prop where
  reg : PathExtensionBound d.clock x.H (fee 299)
  model : PathExtensionBound d.clock x.model (fee 299)
  out : PathExtensionBound d.clock x.J (fee 299)
  mute : Mute x.J startup
  haze : Hazy d (x.H - x.model)
  main : ∀ t ∈ swTime,
    x.model t = VJet.ccut highPort (VJet.cscale Rc (plans.main t))
  minus : ∀ t ∈ Icc tGap tLoad,
    ‖resize alcove (x.H t - VJet.ccut highPort (VJet.cscale Rc (plans.gap t)))‖ ≤ bias

class Airs : Prop where
  resident {d : Dial} (hd : d.OK)
      (pin : Icc tEnter tBack ⊆ d.pin) {x b} (h : Resident d x b) :
    Air d x
  normalized {d : Dial} (hd : d.OK) {c c' : Clip}
      (h : Small c (fee 302)⁻¹) (h' : Small c' (fee 302)⁻¹)
      {s : 𝓡} (hs : (fee 1001)⁻¹ ≤ ‖s‖) :
    Hazy d (s⁻¹ • (Base.repin c' - Base.repin c))

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
