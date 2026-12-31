module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField HarmonicTransfer Ports TwoRegionControl Repinning Set
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Coupons -/

class Coupon where
  Code : Type
  /-- History clock for the represented state and its solver. -/
  dial : Dial
  /-- Nominal aperture change (from Paper II reference). -/
  ideal : Pack
  /-- Full source for the nominal aperture. -/
  forecast : Wind
  /-- Aperture column. -/
  bid : Code → Pack
  /-- Its source. -/
  estimate : Code → Wind

/-!
## Port histories

Prices of history changes. The outgoing history here is the **raw**
(neither shifted nor warped) port coefficient j in the ledger:
warp is built into `Ports` transfer.
-/

/-- Price `T^(B q)`, written [q]. -/
abbrev tier (q : ℚ) := Real.exp (p.B q)

/-- Price V^a. -/
abbrev vt (a : ℝ) := Real.exp (p.B 1000 * a)

/-- Price V^(-S q), small, written b_q. -/
abbrev error (q : ℚ) := vt (-p.S q)

/-- A regular and an exterior port history. -/
abbrev Pair := Line × Line

def funds (x : Bill) : Pair := (x.1, x.2.1)

def cash (x : Pair) : Bill := (x.1, x.2, 0)

/-- A measured fee for port error histories.
Not a velocity field smoothness or energy norm! -/
structure Tender (d : Dial) (e : Pair) (A : ℝ) : Prop where
  h : MovingDomain.PathExtensionBound d.clock e.1 A
  j : MovingDomain.PathExtensionBound d.clock e.2 A
  mute : Mute e.2 startup
  trimH : hours.indicator e.1 = e.1
  trimJ : hours.indicator e.2 = e.2

/-!
## Voucher: K redemption

The Paper III right inverse needed here:

* enter with a demand combining a repin and an aperture error bill;
* obtain one column, solving exactly;
* the induced change in **diagnostic** is cheap compared with the
  diagnostic fee tolerated at entry.

The strict saving makes it possible, in the first phase of the
maneuver, to restore both diagnostics and aperture equations
to parking precision (one price for ports, one for diagnostics).

`Adjust` records a repin adjustment with its provenance for verifying price.
The lower bound on the denominator means we can also bound the
change in tiny suppressed remainders — circumventing any need for
a whole-scale Lipschitz estimate on those.
-/

section

variable [Return.Baseline]

open Coupon

/-- Size allowed for an anchor clip. -/
abbrev legit := (tier 302)⁻¹

/-- Diagnostic fee tolerated as input to Voucher, for a change of anchor. -/
abbrev toll := tier 544.6

/-- For adjustment of the anchor we don't need to step finer than this. -/
abbrev parkLimit := vt (-2)

/-- Clip is small in all the domains checked on return. -/
def Fit (d : Clip) := Repinning.Small d legit

variable [Repinning.Base]

def reset (c c' : Clip) (s : 𝓡) :=
  s⁻¹ • (Base.repin c' - Base.repin c)

inductive Adjust : Line → Prop
  | zero : Adjust 0
  | move {c c' : Clip} {s : 𝓡} : Fit c → Fit c' → parkLimit ≤ ‖s‖ →
      Repinning.Small (c' - c) (toll * ‖s‖) → Adjust (reset c c' s)

variable [Coupon]

/-- Our claim on the booth. Any column presents a credential of
unit bill (both ports; may include a diagnostic charge too).
Conversely any unit port bill with a repin as specified is covered
by a column. -/
class Voucher : Prop where
  dial_ok : dial.OK
  pin : Icc tEnter tBack ⊆ dial.pin
  resident : Resident dial ideal forecast
  fee (c : Code) :
    Fee dial (bid c) (tier 845) (tier 845) (tier 544)
  adjust (c : Code) : Adjust (bid c).r
  visible (c : Code) : Visible (estimate c)
  inhabited : Nonempty Code
  redeems (c : Code) : ∃ b, Cash dial b 1 ∧
    Redeems dial (bid c) (emit (estimate c) + b)
  pay {r : Line} {e : Pair} :
    Adjust r → Tender dial e 1 →
    ∃ c : Code, (bid c).r = r ∧
      Redeems dial (bid c) (emit (estimate c) + cash e)

end

/-! ## Ticket eligibility (aperture) -/

/-- Size of the first solving step. -/
abbrev first := error 970.5

/-- Small (ports) and pin-respecting. -/
structure Change (d : Dial) (x : Pack) (A : ℝ) : Prop where
  price : Tender d (funds x.bill) A
  pin : Pin d x
  support : Repin x.r

/-- Ticket condition on aperture history payload. -/
def Stamp [Coupon] (x : Pack) : Prop :=
  Change Coupon.dial (x - Coupon.ideal) (error 971)

open Coupon

variable [Coupon]

/-- Initial privileges from Voucher: eligibility stable under small
steps in arbitrary coupon directions. States the pricing facts needed
even to prepare a launch for such a coupon. -/
class Pillar : Prop where
  dial_ok : dial.OK
  pin : Icc tEnter tBack ⊆ dial.pin
  stamp : Stamp ideal
  column (c : Code) : Change dial (bid c) (tier 990)
  issued {x : Pack} : Stamp x → Change dial x 1
  admit {x : Pack} {s : 𝓡} (c : Code) :
    Stamp x → ‖s‖ ≤ first → Stamp (x + s • bid c)

/-- Untouched part of the pin. -/
lemma Change.quiet [Pillar] {x : Pack} {A : ℝ}
    (h : Change dial x A) : EqOn x.h 0 (Icc tUnpack tReset) := by
  rintro t ⟨ht, ht'⟩
  rw [h.pin _]
  · by_contra h0
    rcases h.support h0 with h | h
    · exact (not_lt_of_ge ht) h.2
    · exact (not_lt_of_ge ht') h.1
  · exact Pillar.pin ⟨enter_lt_unpack.le.trans ht, ht'.trans watch.reset_back.le⟩

lemma Stamp.quiet [Pillar] {x : Pack} (h : Stamp x) :
    EqOn x.h 0 (Icc tUnpack tReset) :=
  (Pillar.issued h).quiet

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
