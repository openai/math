module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Script
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AggregatingAngularProfiles

/-!
# Reading an aperture script

Paper III §§RP, RQ: how a script
organizes

* selection by room and angle,
* clearance plateaus,
* the clock pulses and probe apertures on their plateaus,
* probe strengths and dial settings.

Its wick is the gate layout; its voice is the unmodulated
single-component launch. Most statements are static, i.e. about
labels and angles, not dynamics.

Mask levels by role:
0 voice, 1 dial, 2 wick, 3 Booth mask, 5 Booth buffer,
8 claims, 12 mode selection. `tag` addresses inside
an aperture are unambiguous even with these buffers.

This file sets the vocabulary and budgets. `Ribbon` proves
`Cellar.wick` and `Budget` lemmas on gate layout and dials;
`Carrier` proves `Budget.voices`, `ward`, `pair` and `Cellar.billing`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set NonlinearStack
open scoped FastCol Matrix

variable [Scale] {n J : ℕ} {I : Type}

namespace Angles

variable (a : Angles I n)

/-- Distinguished angular coordinate for each slot. -/
def tick : Cue → I
  | .one => a.one
  | .two => a.two
  | .clock => a.clkTick
  | .probe => a.probeTick

/-- Angular mode for a tag, normalized on the tick. -/
def mode [DecidableEq I] : Tag n → I → 𝓡
  | .one => Pi.single a.one 1
  | .two => Pi.single a.two 1
  | .clock i => a.clock i
  | .probe i _ j => a.probe i j

end Angles

namespace Script

/-! ## Fields -/

/-- Clearance target signals (from previous play). -/
abbrev Reset (I : Type) := Knurl I × Knurl I
/-- Index a scalar grid field by lane, beat, slope (or slope index). -/
abbrev Density (n : ℕ) := Fin n → 𝓡 → 𝓡 → AsymptoticVector3 → 𝓡

variable (c : Script n) (a : Angles I n)

variable [Fintype I]

/-- Sum over a slot's tags. -/
def bill (q : Cue) (price : Tag n → 𝓡) :=
  match q with
  | .one => price .one
  | .two => price .two
  | .clock => ∑ i, price (.clock i)
  | .probe => c.pile fun i b j => price (.probe i b j)

/-- Total mask at one level, by slot. -/
def curtain (q : Cue) (s : ℕ) (z : Banner.Z I) :=
  c.bill q fun t => c.atom a t s z

/-- Gate layout. -/
def wick [DecidableEq I] (q : Cue) : Wick I where
  tick := a.tick q
  χ := c.curtain a q 2
  mode z k :=
    match q with
    | .one => a.mode .one k
    | .two => a.mode .two k
    | .clock | .probe => c.bill q fun t => c.atom a t 12 z * a.mode t k

/-- Single-component launch profile. `w` is the pair of signals
for clearance (ignored without rinse). -/
def voice (w : Reset I) (q : Cue) (z : Banner.Z I) :=
  match q with
  | .one => c.first a (w.1 z) z.1 z.2
  | .two => c.second a (w.2 z) z.1 z.2
  | .clock => c.train a z.1 z.2
  | .probe => c.song a z.1 z.2

/-- Clock or clearance strength (before pitch factor).
On probe slots this is set to zero. -/
def gain (w : Reset I) (q : Cue) (z : Banner.Z I) :=
  match q with
  | .one => c.dFirst a (w.1 z) z.1 z.2
  | .two => c.dSecond a (w.2 z) z.1 z.2
  | .clock => c.dTrain a z.1 z.2
  | .probe => 0

/-- Tick derivative of the launch. -/
def dv [DecidableEq I] (w : Reset I) (q : Cue) :=
  dirDerivWithin univ (Banner.e (a.tick q)) (c.voice a w q)

/-- Weak price for both launch and tick derivative at a probe. -/
def probePrice :=
  ‖csqrt (c.ε * c.mesh.step)‖ * ‖c.mesh.J‖

/-! ## Budget -/

/-- Price of a spatial cutoff or coefficient. -/
structure Stamp (B : Banner I J) (f : AsymptoticVector3 → 𝓡) (p : ℝ) : Prop where
  reg : RegularOn f B.W
  jet : ∀ x ∈ B.W, JetBound B.xdirs f x p

/-- Probe envelope cutoff, with lane mask. -/
def dew (s : ℕ) (i : Fin n) (b j : 𝓡) (x : AsymptoticVector3) :=
  (c.lane i).room s x * (c.lane i).window s b (c.mesh.slope j) x

/-- Beat and slope-index grid. -/
def grid (i : Fin n) := (c.lane i).keys ×ˢ c.mesh.keys

/-- Evaluate a density in slope coordinates on the grid. -/
abbrev onGrid (d : Density n) : Density n :=
  fun i b j => d i b (c.mesh.slope j)

/-- Price for a family indexed by lane, beat and slope index. -/
structure GridCost (B : Banner I J) (d : Density n) (p : ℝ) : Prop where
  ni (i) : NearlyInternalOn
    (fun z : AsymptoticVector3 × 𝓡 × 𝓡 => d i z.2.1 z.2.2 z.1) (B.W ×ˢ c.grid i)
  stamp (i) : ∀ b ∈ (c.lane i).keys, ∀ j ∈ c.mesh.keys, Stamp B (d i b j) p

variable (B : Banner I J)

/-- Sufficient budget for wick layout, before checking gate laws. -/
structure Cellar : Prop where
  legal : c.Legal
  w_add {x y} : x ∈ B.W → ‖B.dx * y‖ < 1 → x+y ∈ B.W
  da (k) : 1 ≤ ‖B.da k‖
  clearance : c.rinse →
    B.slot a.one < B.slot a.two ∧ B.slot a.two < B.slot a.clkTick
  later : B.slot a.clkTick < B.slot a.probeTick
  clock (i) : B.TickMark a.clkTick (a.clock i) ‖c.mesh.J‖
  probe (i) : ∀ j ∈ c.mesh.keys, B.TickMark a.probeTick (a.probe i j) 1
  probe_ni (i) : NearlyInternalOn (a.probe i) c.mesh.keys
  room (s : ℕ) : s ≤ 64 → Stamp B (c.room s) 1
  lane (s : ℕ) : s ≤ 64 → ∀ i, Stamp B ((c.lane i).room s) 1
  dew (s : ℕ) : s ≤ 15 → c.GridCost B (c.dew s) 1

variable [DecidableEq I]

/-- Spec for clearance targets. -/
structure Buttons (w : Reset I) (p : ℝ) : Prop where
  one : B.Ratchet (B.slot a.one) w.1
  two : B.Ratchet (B.slot a.two) w.2
  bound : ∀ z ∈ B.S, ‖w.1 z‖ ≤ p ∧ ‖w.2 z‖ ≤ p

/-- Total launch budget. Price `p` covers clock and clearance
strengths; asks the rate price. -/
structure Budget (w : Reset I) (p : ℝ) : Prop extends c.Cellar a B where
  ok : B.OK
  uses {q} : c.Use q → (c.wick a q).Uses B (B.slot (a.tick q))
  core : c.rinse → ∀ x ∈ B.W, c.room 64 x ≠ 0 → x ∈ B.core
  lane_core (i) : ∀ x ∈ B.W, (c.lane i).room 64 x ≠ 0 → x ∈ B.core
  price : 1 ≤ p
  rate (i) : ∀ b ∈ (c.lane i).keys, Stamp B ((c.lane i).rate b) p
  rate_ni (i) :
    NearlyInternalOn (fun z : AsymptoticVector3 × 𝓡 => (c.lane i).rate z.2 z.1)
      (B.W ×ˢ (c.lane i).keys)
  buttons : c.rinse → Buttons a B w p

/-! ## Ward: exposure facts -/

variable (w : Reset I) (p : ℝ)

/-- First plateau exposed with clearance achieved. -/
structure First (z : Banner.Z I) : Prop where
  active : (c.wick a .one).lit z
  plateau : c.atom a .one 0 z = 1
  target : c.gain a w .one z = w.1 z

/-- Both plateaus. -/
structure Both (z : Banner.Z I) : Prop where
  first : c.First a w z
  active : (c.wick a .two).lit z
  plateau : c.atom a .two 0 z = 1
  target : c.gain a w .two z = w.2 z

/-- Exposure at clock tag (even the buffer aperture). -/
structure ClockTag (z : Banner.Z I) (i : Fin n) : Prop where
  room : (c.lane i).room 64 z.1 = 1
  clearance : c.rinse → c.Both a w z
  envelope : ∃ b ∈ (c.lane i).keys, |c.gain a w .clock z| ≤ |(c.lane i).rate b z.1|

/-- Exposure at probe tag. -/
structure ProbeTag (z : Banner.Z I) (i : Fin n) (b j : 𝓡) : Prop where
  clock : c.ClockTag a w z i
  active : (c.wick a .clock).lit z
  plateau : c.atom a (.clock i) 0 z = 1
  target : c.gain a w .clock z = (c.lane i).rate b z.1
  slope :
    |(c.mesh.slope j - (c.lane i).peak b z.1) / (c.lane i).width b z.1| < 1

/-- Whole-slot facts, at one label/angle; see `Ward`. -/
structure Track (z : Banner.Z I) (q : Cue) : Prop where
  fold : Fold 15 (c.curtain a q · z)
  bound {s} : s ≤ 15 → ‖c.curtain a q s z‖ ≤ 1
  occupant {s} : s ≤ 15 → c.curtain a q s z ≠ 0 →
    ∃ t, c.OKTag t ∧ t.cue = q ∧ c.atom a t s z ≠ 0
  strong : q ≠ .probe →
    c.dv a w q z = c.factor * c.gain a w q z ∧
    ‖c.gain a w q z‖ ≤ p ∧ ‖c.voice a w q z‖ ≤ ‖c.factor‖ * p
  silent : ¬(c.wick a q).lit z → c.gain a w q z = 0 ∧ c.dv a w q z = 0

/-- What can be heard, and what must have played at the same angle already. -/
structure Ward (z : Banner.Z I) : Prop where
  track {q} : c.Use q → c.Track a w p z q
  fold {t} : c.OKTag t → Fold 15 (c.atom a t · z)
  unique {t t'} : c.OKTag t → c.OKTag t' → t.cue = t'.cue →
    c.atom a t 15 z ≠ 0 → c.atom a t' 15 z ≠ 0 → t = t'
  select {t} : c.OKTag t → c.atom a t 15 z ≠ 0 →
    ∀ s, s ≤ 15 → c.curtain a t.cue s z = c.atom a t s z
  mode {t} : c.OKTag t → c.atom a t 8 z ≠ 0 →
    (c.wick a t.cue).mode z = a.mode t
  one : c.rinse → c.atom a .one 8 z ≠ 0 → c.room 64 z.1 = 1
  two : c.rinse → c.atom a .two 8 z ≠ 0 → c.First a w z
  clock {i} : c.atom a (.clock i) 8 z ≠ 0 → c.ClockTag a w z i
  probe {i b j} : c.OKTag (.probe i b j) → c.atom a (.probe i b j) 8 z ≠ 0 →
    c.ProbeTag a w z i b j
  envelope : c.rinse →
    |c.gain a w .one z| ≤ |w.1 z| ∧ |c.gain a w .two z| ≤ |w.2 z|
  weak : ‖c.dv a w .probe z‖ ≤ c.probePrice ∧
    ‖c.voice a w .probe z‖ ≤ c.probePrice
  open_plateau : c.rinse → c.room 0 z.1 ≠ 0 →
    z.2 a.one = 0 → z.2 a.two = 0 → c.Both a w z

/-! ## Pair estimates -/

/-- Tag stability implication. -/
def Adjacent (z z' : Banner.Z I) : Prop :=
  ∀ ⦃t⦄, c.OKTag t → ∀ ⦃s⦄, s ≤ 13 →
    c.atom a t s z ≠ 0 → c.atom a t (s+2) z' = 1

/-- Changes through `δ` of strong controls (excluding rates, `w`). -/
structure Drift (z z' : Banner.Z I) (δ : ℝ) : Prop where
  room : c.rinse → ∀ s ≤ 64, ‖c.room s z.1 - c.room s z'.1‖ ≤ δ
  lane (i) : ∀ s ≤ 64, ‖(c.lane i).room s z.1 - (c.lane i).room s z'.1‖ ≤ δ
  clearance : c.rinse → ‖z.2 a.one - z'.2 a.one‖ ≤ δ ∧ ‖z.2 a.two - z'.2 a.two‖ ≤ δ
  clock (i) : ‖a.clock i ⬝ᵥ (z.2 - z'.2)‖ ≤ δ

/-- Tag stability for neighboring pairs; finer strong-slot gain estimate. -/
structure Pair (z z' : Banner.Z I) : Prop where
  narrow : ‖B.cap (z - z')‖ < 1 → c.Adjacent a z z'
  strength {δ} : 0 ≤ δ → c.Drift a z z' δ →
    (∀ i, ∀ b ∈ (c.lane i).keys, ‖(c.lane i).rate b z.1 - (c.lane i).rate b z'.1‖ ≤ p * δ) →
    (c.rinse → ‖w.1 z - w.1 z'‖ ≤ p * δ ∧ ‖w.2 z - w.2 z'‖ ≤ p * δ) →
    ∀ q, c.Use q → ‖c.gain a w q z - c.gain a w q z'‖ ≤ p * δ

/-! ## Billing -/

/-- Probe dial. -/
structure Sends (d : Density n) (l : 𝓡) (P : ℝ) : Prop where
  ratchet : B.Ratchet (B.slot a.probeTick) (fun z => c.issue a d l z.1 z.2)
  price : ∀ z ∈ B.S, ‖c.issue a d l z.1 z.2‖ ≤ ‖(l ^ 2 * c.ε)⁻¹‖ * P
  tag {z} : z ∈ B.S → ∀ {i b j}, c.OKTag (.probe i b j) →
    c.atom a (.probe i b j) 0 z ≠ 0 →
    c.issue a d l z.1 z.2 = (l ^ 2 * c.ε)⁻¹ * c.onGrid d i b j z.1

section
variable {W : World I} (u : Isle W J) (slot : Slot J) (x : AsymptoticVector3)
    (q : (I → 𝓡) → 𝓡) (v : Fin n → 𝓡 → 𝓡 → 𝓡)
    (S : Fin n → 𝓡 → 𝓡 → 𝓡 → AsymptoticMatrix3)

/-- At fixed label `x`, chain payoffs tagged by lane, beat and slope index.
On each atom:

* `v` is the multiplier (`q`), e.g. unit or dial increment;
* when the launch and multiplier are nonzero, the chain pays stress `S`.

No near-internality of `v`, `S` required. -/
structure Checks : Prop where
  song (θ) : u.amp slot (x, θ) = c.song a x θ
  multiplier : NearlyInternalOn q univ
  tag {i b j θ} : c.OKTag (.probe i b j) → u.amp slot (x, θ) ≠ 0 →
    c.atom a (.probe i b j) 0 (x, θ) ≠ 0 →
    q θ = v i b j ∧ (v i b j ≠ 0 → u.Pays slot (x, θ) u.start (S i b j))

/-- Total payoff after angular averaging; squared amplitudes as weights. -/
def payout (t : 𝓡) : AsymptoticMatrix3 :=
  ∑ i, isum 0 (c.lane i).top fun b => isum (-c.mesh.J) c.mesh.J fun j =>
    (v i b j * (c.mist j * c.fog i b j x) ^ 2) • S i b j t

end

end Script
end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
