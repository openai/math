module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferNominal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastVJet

namespace Transfer

open Program TwoRegionControl Slot Match Set
open Real (exp)

section Local
variable [Scale] [p : Params] [Capacity]

/-- Solution data for two-way transfer. -/
class Event where
  domain : Set 𝓡
  body : 𝓡 → Raw
  omega1 : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  b1 : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  ambient : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  /-- Regular port, normalized on radius Rc. -/
  H : Wave degree
  /-- Singular port, normalized on radius 1. -/
  J : Wave degree
  /-- The measurement fed into the rule. -/
  wind : Wind
  /-- Rule's recoding of the other measurement. -/
  anchor : Anchor
  trim : Tip.Ctrl

open Event
variable [Nominal] [Commission] [Stress] [Event]

/-- Combined velocity of layer. -/
def combo (s : 𝓡) (x : AsymptoticVector3) := (body s).b x + tau • b1 s x

/-- For exterior readings this velocity is faded in starting at launch. -/
def source (s : 𝓡) (x : AsymptoticVector3) := Nominal.fade s • combo s x

/-- The prescribed program. -/
def request := score wind anchor trim

/-- Field of regular port. -/
def regular (s : 𝓡) := regField (Event.H s)

/-- Incident prescription. Up through plus, use the pure main program
instead of the matched regular field. Starting with issue, add the
child's singular field on top. -/
def incident (s : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (if s ≤ tBack then VJet.ceval (Nominal.main s) x else regular s x) +
  (if 1 ≤ s then singField s (Event.J (psi s)) x else 0)

/-- Field from the neighboring larger slot: `eq:A18.1`. -/
def plate (s : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  let y := center (phi s) + Nscl⁻¹ • x
  Nscl⁻¹ • (combo (phi s) y + regular (phi s) y + boost)

/-- Layer and equations, clearance, specification of incident field. -/
class Foundation : Prop where
  interval : Icc Nominal.launch last ⊆ domain
  equations : Vortex.FirstVariation domain ambient Nominal.gamma body omega1 b1
  support : ∀ s ∈ Icc Nominal.launch last, ∀ x, body s x ≠ 0 ∨ omega1 s x ≠ 0 →
    Slot.clearance s x
  ambient_eq : ∀ s ∈ Icc Nominal.launch last, ∀ x, ‖x‖ ≤ 1 →
    (1 ≤ s → ‖rStar‖ ≤ ‖x - center s‖) → ambient s x = incident s x
  breeze : Breeze wind
  observation : ∀ s ∈ swTime, ∀ x ∈ deck, wind s x = rSide⁻¹ • source s (ofSide x)
  actuated : anchor ∈ anchorBox
  trim_ok : trim.Good
  coarse : ∀ s ∈ Icc 0 last, ∀ X, cmag X ≤ 0.2 →
    ‖combo (phi s) (center (phi s) + rStar • X)‖ ≤ exp (p.B 300)

/-- D, read from parent, as function of child slot time. -/
def delivered (s : 𝓡) := inhale degree (phi s) (combo (phi s))

/-- E, from this slot. -/
def broadcast (s : 𝓡) := exhale degree (source s)

/-- Coarse time regularity scale (local depth dependence via `rapid`). -/
abbrev stepsAt (s) := steps (max (scalePowerNorm 4) (rapid s))

/-- Exact port matches (except last truncation on the singular one).

Identity on closed intervals, thus including derivatives (one-sided
at the endpoints); global first derivative bound independent of depth.
For the singular match `Warped` specifies all domains and in particular
both pre-truncation matching and matching through prescribed depths. -/
class Echo : Prop where
  agree : ∀ s, s ≤ onset → Event.H s = request s
  /-- On the collar from time $3/4$ onward, the regular return is bounded by `retAmp`. -/
  late_return_bound : ∀ s ∈ collar, 0.75 ≤ s → ‖Event.H s‖ ≤ retAmp
  exact_eq : ∀ s ∈ Icc 0 last, Event.H s = delivered s + down (phi s) (Event.H (phi s))
  negative : ∀ s, s ≤ 0 → Event.J s = 0
  warp : Warped broadcast Event.J
  reg : RegularOn Event.H collar
  jet : ∀ s ∈ collar, JetBound (stepsAt s) Event.H s cost
  der : ∀ s ∈ collar, ‖deriv Event.H s‖ ≤ scalePowerNorm 15
  sing : ∀ s ∈ collar, JetBound (stepsAt s) Event.J s emitAmp

/-- Allowed size of the jet discrepancy between the plate and regular fields. -/
abbrev liftError := exp (-p.B 1030)

/-- Radius of the ball on which the plate jet estimate holds. -/
abbrev scopeRadius := ‖Rc‖ / e 1050

abbrev accuracy := exp (-p.B 1010)

/-- Side reading using the field from the larger neighboring source. -/
def neighbor (s : 𝓡) (x : AsymptoticVector3) :=
  let y := ofSide x
  rSide⁻¹ • (source s y + (plate s y - regular s y))

/-- Comparison to the neighbor field, including on side observations. -/
class NearField : Prop where
  sound : Return.Sound (Icc 0 last) (fun _ => Metric.closedBall 0 ‖rSide‖)
    (Return.fee 265)⁻¹ liftError (plate - regular)
  side : DeckDist wind neighbor accuracy

/-- Return diagnosis. Actuators used are the ones obtained from the
observed return by the rule. Also comparison with the neighbor version. -/
class Returns : Prop where
  diagnoses : ∃ c c',
    Return.Diagnoses (Return.fee 266) Nominal.shore (combo + regular) regular c ∧
    Return.Diagnoses (Return.fee 269) Nominal.shore (combo + plate) plate c' ∧
    Commission.rule.recode c.inverse = anchor ∧
    CoveDist c.inverse c'.inverse accuracy

end Local

/-! ### Intermediate law for the proof -/

variable [Scale] [Params] [Capacity] [Nominal] [Commission] [Stress] [Event]

/-- Relationship with solution of `Match`.

* `request + r.regular`: what the layer delivers, up to contribution
  of fast part of regular port in the parent.
* `r.outgoing`: actual singular readout.
-/
class AlgebraLaw : Prop where
  /-- The program requests no regular signal from time $3/4$ onward. -/
  request_eq_zero : ∀ s, 0.75 ≤ s → request s = 0
  play : Playable request
  matched : ∃ (y : Trial degree) (r : Readouts degree), y.Matches r ∧
    (∀ s, Event.H s = request s + y.slow.ret s + y.fast.ret s) ∧
    Event.J = y.sing ∧
    (∀ s ∈ Icc 0 last,
      delivered s + down (phi s) (y.slow.ret (phi s)) = request s + r.regular s) ∧
    (∀ s ∈ collar, r.outgoing s = broadcast s)

end Transfer

/-!
### Base diagnostic chart

This diagnosis agrees with the anchors in the measured rule, via the
analytic feedback. It includes vacuum clearance.
-/

namespace Return

open TwoRegionControl Transfer

variable [Scale]

class Baseline where
  chart : Chart

open Baseline
variable [Params] [Capacity] [Nominal] [Slot.Stress] [Commission] [Event] [Baseline]

class BaselineLaw : Prop where
  diagnoses : Diagnoses (fee 266) Nominal.shore (combo + regular) regular chart
  recode : Commission.rule.recode chart.inverse = Event.anchor
  far : ∀ t ∈ parentTimes, t ≤ Slot.flip →
    ∀ x ∈ coveBall, ‖chart.parent t x‖ = ‖rSide‖
  vacuum : ∀ t ∈ parentTimes,
    ∀ x ∈ tube coveBall (fee 266)⁻¹ (chart.parent t),
      Event.body t x = 0 ∧ Event.omega1 t x = 0

end Return

/-! ### Timing lemmas -/

namespace Transfer

open TwoRegionControl Slot Set

variable [Scale] [Params]

theorem back_lt_onset [FarApart] : tBack < onset :=
  watch.back_lt.trans (lt_trans (by norm_num) onset_lower)

variable [Capacity] [Nominal]

theorem reading_mem [Proper] {s} (hs : s ∈ Icc 0 last) :
    phi s ∈ Icc Nominal.launch last :=
  ⟨launch_lt_one.le.trans (phi_zero ▸ phi_mono hs.1), (phi_mono hs.2).trans_eq phi_last⟩

variable [Commission] [Stress] [Event]

/-- Through time `tBack`, agreement with the request identifies the regular
return with the response of the rule. The trim has yet to start. -/
theorem regularPort_eq_response [FarApart] [Proper] [Foundation]
    (agree : ∀ s, s ≤ onset → Event.H s = request s) {s} (hs : s ≤ tBack) :
    Event.H s = Commission.rule.respond Event.wind Event.anchor s := by
  rw [agree s (hs.trans back_lt_onset.le), request, score, Pi.add_apply,
    (Proper.after_active Foundation.trim_ok).before hs, add_zero]

omit [Params] [Nominal] [Commission] [Stress] in
/-- Up to time $1$, the slot samples the causal input at a nonpositive time. -/
theorem singularPort_psi_eq_zero (causal : ∀ s, s ≤ 0 → Event.J s = 0) {s} (h : s ≤ 1) :
    Event.J (psi s) = 0 :=
  causal _ (psi_le.mpr (h.trans_eq phi_zero.symm))

end Transfer
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
