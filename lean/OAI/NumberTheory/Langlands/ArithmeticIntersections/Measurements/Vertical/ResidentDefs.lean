module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-!
# Residence: kit implementation with idempotence at component scale
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

variable (c : LocalScene p N)

/-- Finite specification of stock from records and powers in open-label charts.
`step` keeps a single rational step (= with repetitions, an integer powers
request). `span` keeps the full request. -/
inductive Program (K : Kit c.s p N L) : Set (Offer c.s p N L) → Prop
  | nil : Program K ∅
  | bit (x : Book N) (u : Set L) : Program K {Offer.record x u}
  | step (x : Book N) {Z : Signal p L} (h : K.Open Z) (b : ℝ) (q : ℚ≥0) :
      Program K {Offer.step c.frame x Z b q}
  | span (x : Book N) {Z : Signal p L} (h : K.Open Z) (b : ℝ) :
      Program K (full c.frame x Z b)
  | union {S T} (h : Program K S) (g : Program K T) :
      Program K (S ∪ T)

/-- Stock admits finite specification (doesn't include goodness). -/
def Printed (K : Kit c.s p N L) : Prop :=
  Program c K K.stock

variable [Finite L]

/-- Robust cost bound for introducing a passive probe after a kit, through
all compatible surroundings and kit extensions, after any label pullback.
`P` is a background probe. -/
def Through (P : Probe c.D.data L) (K : Kit c.s p N L)
    (x : Probe c.D.data L) (d : ℝ) : Prop :=
  ∀ ⦃M : Type⦄ [Finite M] (g : M → L)
    {H : Kit c.s p N M},
    H.Good → (K.pull g).Sub H → ∀ {T : Stamp c.s p N M}, T.Legal H.osc →
    total c (P.pull g) H T * x.pull g ≤ (total c (P.pull g) H T).shift d

/-- A normalized price. -/
def output (K : Kit c.s p N L) (t : ℝ) : Probe c.D.data L :=
  (bill c K .one).shift t

/-- Implements a state to a given precision. The normalized price is
equivalent (up to that precision) and *after* purchase the state costs
as little as the precision (with no constraint on new queries to the
kit's own variables other than legality). -/
structure Abode (x : State c.D.data L) (ε : ℝ) (K : Kit c.s p N L) (t : ℝ) :
    Prop where
  good : K.Good
  printed : Printed c K
  upper : output c K t ≤ x.val.shift ε
  lower : x.val ≤ (output c K t).shift ε
  through : Through c 1 K x.val ε

/-- Approximable by kit purchases, with absorption after purchase. -/
def Resident (x : State c.D.data L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K t, Abode c x ε K t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
