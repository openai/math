module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition

/-!
# Lift of a solution to high port degrees

Additional baseline data for further assembly.

* Regular port: add high modes of delivery only. The resulting port
  includes the cap information, up to a very small rematch residual.
  Indeed, feeding back the extra terms through the regular port transfer
  only affects it by very small coefficients (we're reading them in
  a tiny neighborhood of zero).
* Singular port: even simpler. Change radius to Rc, set high modes zero.
  This doesn't affect evaluation at all, and the matching issue concerns
  only the high coefficients. But these are tiny upon changing radius,
  effectively trading some of the extra range (1 to Rc) of access to
  multipole data for showing even the high coefficients are matched.
* The effective regular port used in equations omits high modes and
  also omits the residual in main-program suppression.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Transfer

open Analysis.AsymptoticField Program TwoRegionControl Slot Match Set
open Real (exp)
open scoped FastCol

variable [Scale] [p : Params]

/-- Time band including a small negative collar. -/
def band : Set 𝓡 := {s | s ∈ collar ∧ (0 ≤ s ∨ ‖s‖ < exp (-p.B 301))}

abbrev price := exp (p.B 294)

abbrev widths (s) := steps (price * max 1 (rapid s))

structure High (w : Wave highPort) : Prop where
  reg : RegularOn w band
  jet : ∀ s ∈ band, JetBound (widths s) w s price
  der : ∀ s ∈ band, ‖deriv w s‖ ≤ price

variable [Capacity] [Nominal] [Commission] [Stress] [Event]

/-- Exterior size of final combined source. -/
class Exterior : Prop where
  bound : ∀ s ∈ Icc 0 Slot.last, ∀ x, 1 < ‖x‖ → ‖source s x‖ ≤ 1

/-- Delivery read to higher order. -/
def delivery (s : 𝓡) :=
  inhale highPort (phi s) (combo (phi s))

class Delivered : Prop where
  high : High delivery

def gap (s : 𝓡) :=
  delivery s - VJet.ccut highPort (VJet.ccut degree (delivery s))

/-- Regular payload. -/
def payload (s : 𝓡) :=
  VJet.ccut highPort (Event.H s) + gap s

/-- Raw exterior jet before warp. -/
def outgoing (s : 𝓡) :=
  VJet.ccut highPort (VJet.cscaleOut Rc (preWarp broadcast Event.J s))

/-- Effective regular jet. -/
def effective (m : Wave 2) (s : 𝓡) :=
  VJet.ccut highPort
    (Event.H s - Commission.rule.respond Event.wind Event.anchor s) +
  VJet.ccut highPort (VJet.cscale Rc (m s))

/-- Larger region where the payload is a good accurate field. -/
abbrev cabin := ‖Rc‖ / e 1068


/-- Lift laws. Field identities, amplitudes and rematch estimates.

See also:
* `cut_gap` and `tiny_gap` (`LiftProof`): the gap consists of high modes
  only, thus becomes very small already at radius `‖Rc‖ / e 1050`.
* `resized` there: the outgoing identity underlying `singular`.
* III, suppression: controlling the gap and main-command miss
  to compare with `effective` even after changing the return booking. -/
class Lift : Prop where
  payload_high : High payload
  outgoing_high : High outgoing
  effective_high {m} : Active tTurn tReset m (e 210) → High (effective m)

  early : ∀ s, s ≤ Nominal.launch → outgoing s = 0
  singular : ∀ s ∈ collar, singFieldR s (outgoing (warp (psi s))) =
    singField s (Event.J (psi s))
  main (m) : ∀ s, s ≤ tBack →
    effective m s = VJet.ccut highPort (VJet.cscale Rc (m s))
  after {m} : Active tTurn tReset m (e 210) →
    ∀ s, tBack ≤ s → effective m s = VJet.ccut highPort (Event.H s)

  regular_match : ∀ s ∈ Icc 0 last,
    ‖delivery s + down (phi s) (payload (phi s)) - payload s‖ ≤ liftError
  exterior_match : ∀ s ∈ Icc 0 last,
    ‖exhaleR highPort (source s) + upR s (outgoing (warp (psi s))) - outgoing s‖ ≤ liftError

  approx : ∀ s ∈ Icc 0 last, ∀ x, ‖x‖ ≤ cabin →
    JetBound (Metric.closedBall 0 cabin) (plate s - regField (payload s)) x liftError

/-! ## Also more precise observation bounds -/


class Panoramic : Prop where
  plate_jet : ∀ s ∈ Icc 0 last, ∀ x, ‖x‖ ≤ scopeRadius →
    JetBound (Metric.closedBall 0 scopeRadius) (plate s - regular s) x liftError
  plate_cds : ∀ s ∈ Icc 0 last, ∀ vs : List AsymptoticVector3, vs.length ≤ degree →
    cds univ vs (plate s) 0 = cds univ vs (regular s) 0
  emission : ∀ s ∈ Icc 0 last, ∀ x, scalePowerNorm (0.5 * Ex.ap) ≤ ‖x‖ →
    JetBound (Metric.closedBall 0 1)
      (source s + singField s (Event.J (psi s)) - VJet.couter (Event.J s)) x liftError

end HarmonicTransfer.Transfer

end

end OAI.MathematicalPhysics.NavierStokes
