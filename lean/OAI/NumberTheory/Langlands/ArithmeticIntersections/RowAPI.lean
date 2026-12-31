module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CrossAlignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ContactDefs

/-!
# Local contact API

The law of combined evaluation at one prime (see
`transfer:local`, `transfer:row`, `transfer:crossing`). Every assertion
except `GradeCross` is formulated even with labels and for a single
**evaluation**.

* `Row.broad`: uniform contact at sufficiently large width, through
  every sufficiently long local window. When a profile meets each
  return orbit in at most two points, much shorter windows also
  qualify; see `FitsPairs`.
* `Row.project`: at *any* width, on actual kernels, the projected
  sum-of-orders contact, with aperture = pitch times smaller frequency.
  Use twice (once reversing the shift) for projection into conditions on
  *both* sides.
* `Row.pair`: a direct lower bound implication for the **specialized**
  contact when evaluation is epic locally to at least one of the two boxes.
* `GradeCross`: grade confinement in a slot (P2 prefix bound).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter TimeGroup
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

open Multiplicative

/-- A sufficient condition that depth d suffices for a profile.
Tests on positive values, at shifts by strictly positive periods.
Every occupied point has at most one occupied point ahead of it. -/
def FitsPairs (p : Nat.Primes) (u : G) (d : ℝ) (f : Profile G) : Prop :=
  let r : TimeGroup G := (ofAdd (logPrime p), u)
  ∀ z : TimeGroup G, 0 < f z →
    ∀ n : ℕ, 0 < n → 0 < f (z * r^n) →
    (f z + f (z * r^n)) * logPrime p * scale z ≤ d ∧
    ∀ k : ℕ, n < k → f (z * r^k) = 0

namespace Tape.Label

variable (l : t.Label G) (p : Nat.Primes)

/-- Exact contact laws on a pair and their supremum profile.
The actual formula also applies singly (`f = g`). -/
structure HasContact (e : P.Eval p) (u : G) (w a b : ℝ) (f g : Profile G) : Prop where
  col_actual : e.gap ⊤ (l.actual p w a b (f ⊔ g)) =
    t.mult * ((b - a) * (f ⊔ g).mass - contact p u (f ⊔ g))
  col_sp : e.gap ⊤ (l.spKernel p w a b (f ⊔ g)) =
    t.mult * ((b - a) * (f ⊔ g).mass)
  excess : e.gap (l.spKernel p w a b (f ⊓ g)) (l.spKernel p w a b f ⊔ l.spKernel p w a b g) =
    t.mult * (contact p u (f ⊔ g) + contact p u (f ⊓ g) - contact p u f - contact p u g)

structure Row (h : P.Eval p → G) : Prop where
  broad (cap : Profile G) : ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ᶠ w in atTop, ∀ e, ∀ a b : ℝ, a ≤ b →
      ∀ f g : Profile G, f ≤ cap → g ≤ cap →
        (d₀ ≤ b - a ∨ FitsPairs p (h e) (b - a) (f ⊔ g)) →
        l.HasContact p e (h e) w a b f g
  project (e : P.Eval p) {w a c b : ℝ} (hw : 0 ≤ w) (hac : a ≤ c) (hcb : c ≤ b)
      {j : ℤ} (hj : j ≠ 0) (f g u : Profile G)
      (pay : ∀ z : TimeGroup G,
        let y := z * (ofAdd (logPrime p), h e)^j
        0 < u z →
        (f z + g y) * aperture p z y ≤ b - a ∧
        b - c ≤ (f z + g y - u z) * aperture p z y) :
    e.gap (((P.place p).slide a b c b (t.T w).obj).push (l.actual p w a b (f ⊔ g)))
      (l.actual p w c b u) = 0
  pair (e : P.Eval p) {w a b : ℝ} (hw : 0 ≤ w) {B C : Box L} {j : ℤ}
      (hj : 0 < j) (band : C.band = B.band.shift (j * logPrime p))
      (long : (B.age + C.age) * logPrime p * B.band.upper ≤ b - a)
      (ep : (t.evR p B w a b).Epic ∨ (t.evR p C w a b).Epic) :
    t.mult * (B.age * C.age * logPrime p * B.band.moment) ≤
      e.gap ⊤ (l.spKernel p w a b B.profile ⊔ l.spKernel p w a b C.profile)

end Tape.Label

/-- In the grade from x to y, prefix is killed by crossing modulo
the image of age tail y. -/
def Tape.GradeCross (t : Tape P L) (p : Nat.Primes) : Prop :=
  ∀ ⦃j B C a b⦄, Cross p j B C a b → j ≠ 0 → ∀ w,
    ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ B.age →
      ∀ ⦃c : ℝ⦄, a ≤ c → c ≤ b →
      (C.age + y - x) * logPrime p * min B.band.upper C.band.upper ≤ b-c →
        t.ageTail p B w a b x ⊓ ((P.place p).slide a b c b (t.S B w).obj).ker ≤
          t.ageTail p B w a b y ⊔ (t.cross p B C w a b).ker

class HaveTapeRow : Prop where
  result {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} (v : l.ValidAt p h) :
    l.Row p h
  grade {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      (ht : t.Valid) {p : Nat.Primes} (hp : p ∈ t.uses) :
    t.GradeCross p

variable [LengthComplete R.G] [HaveTapeRow]

theorem Tape.Label.ValidAt.row [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} (v : l.ValidAt p h) :
    l.Row p h := HaveTapeRow.result v

theorem Tape.Valid.grade_cross (ht : t.Valid) {p} (hp : p ∈ t.uses) :
    t.GradeCross p := HaveTapeRow.grade ht hp

end OAI.NumberTheory.Langlands.ArithmeticIntersections
