module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix
public import OAI.NumberTheory.Langlands.Speaks
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.Profile.OpenStep
public import OAI.NumberTheory.Langlands.FinPlace.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pair

/-!
# Single-leg crossings

What we need from the matching at prime places in a witnessing Artin tape
to bootstrap the formula for prime contact. It suffices to have this for
some witnessing tape, as contact ideals do not depend on that witness.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Base

open FundamentalCurve

open ArithmeticIntersections Profile

variable {B : Base} {F : GField} {L : ℝ} {t : Tape B.P L}

/-- Single-leg matching at an evaluation. -/
structure LegMatch (l : t.Label F.G) (p : Nat.Primes) (e : (B.prime p).Eval) : Prop where
  bandwidth : 0 < L
  mult : 0 < t.mult
  slots : l.HasSlots
  firm {A} : l.RegularLsc A → Jet.Firm l A
  regular {A} : OpenStep A → l.RegularLsc A
  matched {g : F.G} {j : ℤ} {d a c w : ℝ} :
    j ≠ 0 ∨ g ≠ 1 → 0 < a → a ≤ c → 0 < d → d < min (logPrime p) L →
    let A := openLeg 0 d (1:F.G) a
    let C := openLeg (j * logPrime p) (j * logPrime p + d) g c
    d*a < w → d*c < w → l.BraidOK w 0 A C →
    e.Lower (l.mark w A C) ((c-a) * (B.sector p e F).pitchWeight j g)
  separated {g : F.G} {d d' x a c w : ℝ} :
    0 < a → 0 < c → 0 < d → d < min (logPrime p) L →
    0 < d' → d' < min (logPrime p) L →
    Price.Separated (logPrime p) 0 d x d' →
    let A := openLeg 0 d (1:F.G) a
    let C := openLeg x (x + d') g c
    d*a < w → d'*c < w → l.BraidOK w 0 A C →
    ∀ s, 0 ≤ s → e.trace (l.mark w A C).quot s = 0

/-- A witnessing Artin tape with matching exists. -/
def HasLegMatch (B : Base) (F : GField) : Prop :=
  ∃ L : ℝ, ∃ t : Tape B.P L, ∃ l : t.Label F.G,
    l.Speaks (B.artin F) ∧ ∀ p e, LegMatch l p e

end OAI.NumberTheory.Langlands.Base
