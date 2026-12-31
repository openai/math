module

public import OAI.NumberTheory.Langlands.PinAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pin
public import OAI.NumberTheory.Langlands.Base.Sector

/-!
# Knob and compact sectors

API specifies an **alignment**, not definitional: in particular, we
will need to match the compact place at infinity with the
designated arithmetic one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open _root_.MeasureTheory Filter
open ArithmeticIntersections Arith FundamentalCurve Tower

variable {B : Base} {i : Option Nat.Primes}

/-- Rational place. -/
abbrev compactRat (i : Option Nat.Primes) : Place ℚ :=
  Place.ratEquiv.symm i

/-- Read the pin at a compact evaluation; intended under alignment. -/
def Pin.asEval (p : Pin) (e : (B.compact i).Eval) : ℝ :=
  open Classical in
  if h : B.compact i = B.rat (compactRat i) then
    let F := p.eventually_through.exists.choose
    p.down F (B.ratSector (compactRat i) (h ▸ e) F)
  else 0

variable [B.R.NeutralTensor] {T : Tower B}

/-- Read at the chosen evaluation of a compact point. -/
def Pin.asDate {L : T.Level} (p : Pin) (x : L.CompactPt) : ℝ :=
  p.asEval x.eval

variable [HavePin] [B.Valid] [T.Valid]

/-- Natural reading on points. -/
structure Pin.PointLaws (L : T.Level) (p : Pin) : Prop where
  natural (i : Option Nat.Primes) (e : (B.compact i).Eval) : p.asDate (L.compactPt i e) = p.asEval e
  continuous : Continuous (p.asDate (L := L))
  area (i : Option Nat.Primes) : ∫ x, p.asDate x ∂L.compactLaw i = Pin.width (Pin.cut {compactRat i} p)
  endDate (hp : 0 ≤ p) (i : Option Nat.Primes) (w : NNReal) (hw : Pin.width (Pin.cut {compactRat i} p) ≤ w) :
    Arc.EndDate (L.compactLaw i) w p.asDate
  pressure (hp : 0 ≤ p) (a : ℝ) (ha : a < 1) (ha' : 0 < a) :
    ∀ᶠ f in Profile.thin L.K, ∀ x : L.CompactPt, 0 < p.asDate x →
      Level.Pressure x p.asDate f (a * p.asDate x)

variable {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

/-- Consequences at a stage. -/
structure KnobSector (hl : (Level.lie q).IsTape l) : Prop where
  eq_pin {p : Pin} (hp : 0 ≤ p) (fit : p.Fits q)
      (i : Option Nat.Primes) (w : NNReal) (hw : Pin.width (Pin.cut {compactRat i} p) ≤ w) :
    kPin q l w (Pin.cut {compactRat i} p) = hl.pin i w p.asDate
  forward {p d : Pin} (hp : 0 ≤ p) (fit : p.Fits q) (hd : 0 ≤ d)
      (w : ℝ) (f : Profile q.G) (hf : f.mass ≤ w)
      (hr : (t.T w).Rational (l.kernel w f))
      (h : ∀ i e, 0 < d.asEval e →
        Level.Pressure ((Level.lie q).compactPt i e) p.asDate f (d.asEval e)) :
    (t.T w).sat (kPin q l w p) ≤ (t.T w).sat (l.kernel w f) ⊔
      (t.T w).shadow ((-pinLine B d).form +ᵥ (t.T w).form)

structure Pin.Sectors (T : Tower B) [T.Valid] : Prop where
  match_place (i : Option Nat.Primes) : B.compact i = B.rat (compactRat i)
  eval {p : Pin} {F : LField} (hp : p.Through F)
      (i : Option Nat.Primes) (e : (B.compact i).Eval) :
    p.asEval e = p.down F (B.ratSector (compactRat i) (match_place i ▸ e) F)
  lie (q : LieQuotient T.K) {p : Pin} : p.Fits q → Pin.PointLaws (Level.lie q) p
  full (p : Pin) : Pin.PointLaws (.full : T.Level) p
  sector {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (hl : (Level.lie q).IsTape l) : KnobSector hl

class KnobSectorAPI : Prop extends KnobAPI, HavePin where
  sectors {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] : Pin.Sectors T

end OAI.NumberTheory.Langlands.BlochKato.TP
