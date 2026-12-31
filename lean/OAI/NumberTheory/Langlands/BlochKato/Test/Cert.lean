module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Move
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Certificate calculus and numerical interface

`CertificateTheorem` is the existence result for consumption by the energy argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test

open MeasureTheory

/-- A charge bound, relative-band postings, and prime-axis postings are the ask in the
calculus. Postings are lower bounds for revenue coefficients on nonnegative variables. -/
structure Clip (R A : Type) where
  move : Move R A
  region : Set ℝ
  ask : Demand

variable {P R A : Type} {i : Input P} (g : Layout i R A) (p : P)

namespace Clip

structure Good (D : ℝ) (c : Clip R A) : Prop where
  measurable : MeasurableSet c.region
  sites : ∀ x ∈ c.region, c.move.Available g p x
  fund : c.region.Nonempty → c.move.Funded g p c.ask D

def length (c : Clip R A) := volume.real c.region
def charge (c : Clip R A) := c.ask.charge * c.length

def same {B : Type} (a b : B) (r : ℝ) : ℝ := by
  classical
  exact if a = b then r else 0

def part (c : Clip R A) (r : R) (i : R) (b x : ℝ) := same r i (c.region.indicator (fun _ => b) x)

/-- At band r and pitch magnitude x. These are backshifted from clip's
own pitch coordinate via translations or reflections. -/
def band (c : Clip R A) (q : ℝ) (r : R) (x : ℝ) : ℝ :=
  match c.move with
  | .plus _ _ a .. => c.part r a c.ask.a x
  | .square _ h l z .. =>
    c.part r h c.ask.a (q - x) + c.part r l c.ask.b x + c.part r z c.ask.c (x - q)
  | .bridge _ _ u _ v .. => c.part r u c.ask.a x + c.part r v c.ask.c (x - 2*q)
  | .subsidy u _ v => c.part r u c.ask.a x + c.part r v c.ask.c (x - q)

def axis (c : Clip R A) (a : A) : ℝ :=
  match c.move with
  | .plus _ _ _ v h => same a v (c.ask.b * c.length) + same a h (c.ask.c * c.length)
  | .square .. => 0
  | .bridge _ _ _ v .. | .subsidy _ v _ => same a v (c.ask.b * c.length)

end Clip

structure Run (P R A I : Type) where
  multiplier : P → ℝ
  clip : P → I → Clip R A

namespace Run

variable {I : Type}

structure Good (ω : ℝ) (r : Run P R A I) : Prop where
  weight_pos : 0 < ω
  mul_pos (p : P) : p ∈ g.primes → 0 < r.multiplier p
  clip_ok : ∀ p ∈ g.primes, ∀ j, (r.clip p j).Good g p (g.D p (r.multiplier p) ω)
  /-- Thus at most one site per scaled pitch residue mod q. -/
  unique : ∀ p ∈ g.primes,
    ∀ j, ∀ x ∈ (r.clip p j).region, ∀ k, ∀ y ∈ (r.clip p k).region,
    let u := (r.clip p j).move.side.pitch x
    let v := (r.clip p k).move.side.pitch y
    |u - v| < g.q p ∧ (u = v → j = k)

variable [Fintype I]

def charge (r : Run P R A I) :=
  ∑ p ∈ g.primes, r.multiplier p * ∑ j, (r.clip p j).charge

def band (r : Run P R A I) (b : R) (x : ℝ) :=
  ∑ p ∈ g.primes, r.multiplier p * ∑ j, (r.clip p j).band (g.q p) b x

def axis (r : Run P R A I) (a : A) (p : P) :=
  r.multiplier p * ∑ j, (r.clip p j).axis a

end Run

/-- Aggregate any finite number of runs and take lower bounds. -/
inductive Earn (g : Layout i R A) :
    ℝ → ℝ → (R → ℝ → ℝ) → (A → P → ℝ) → Prop
  | run {I : Type} [Fintype I] {ω} {r : Run P R A I} :
    r.Good g ω → Earn g ω (r.charge g) (r.band g) (r.axis)
  | add {ω ω' c c' b b' a a'} :
    Earn g ω c b a → Earn g ω' c' b' a' →
    Earn g (ω + ω') (c + c') (b + b') (a + a')
  | relax {ω c c' b b' a a'} :
    Earn g ω c b a → c ≤ c' →
    (∀ r, ∀ x ∈ (g.band r).span, b' r x ≤ b r x) →
    (∀ i, ∀ p ∈ g.primes, a' i p ≤ a i p) →
    Earn g ω c' b' a'

/-- The charge and revenue guarantees together exceed the energy budget. -/
def Win (g : Layout i R A) : Prop :=
  g.Good ∧ ∃ ω c k : ℝ, 0 < ω ∧ ω ≤ k - ω * g.spectral ∧
    c + ω * g.cat < (k - ω * g.spectral) * (i.rank - g.cat) ∧
    Earn g ω c (fun r _ => k * g.bandCap r) (fun a p => k * g.axisCap a p)

def CertificateTheorem : Prop :=
  ∀ {P : Type} (i : Input P), i.Good →
    ∃ (R A : Type) (_ : Fintype R) (_ : Fintype A) (g : Layout i R A), Win g

end OAI.NumberTheory.Langlands.BlochKato.Test
