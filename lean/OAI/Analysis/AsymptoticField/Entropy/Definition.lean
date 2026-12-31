module

public import OAI.Analysis.AsymptoticField.Point

/-!
# Entropy at polynomial precision

A compact bookkeeping convention for Paper IV (GS seed, CA challenge).
In typical use (`d` nonnegative), a set `S` satisfies `LowBits d S`
if each point can be represented using a common internal pool of size
at most `exp(n^(d + o(1)))`. For
`DCol` this entails **simultaneous** coverage through every polynomial
precision, since to represent a point is to be accurate up to a rapid error.

Constructions through individual polynomial precisions, with the same
bit exponent `d`, already suffice by saturation. (Allow slack in `d` if
needed, i.e. target `LowBits (d₀ + ε) S` for each fixed `ε > 0`.)
Moreover nearly-internal maps preserve low entropy — one just maps the
pool. Pool elements are *not* required to represent points of the set,
nor even moderate points (this is important for external sets).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Entropy

/-! For test lists in GS we want the same thing with a much smaller pool.
Then use `LowBits d S .count` (the exponent applies to the **size** of
the pool rather than to its logarithm). -/

inductive PoolCharge
  | bits
  | count

def PoolCharge.fee : PoolCharge → ℕ → ℝ
  | .bits, k => Real.log (1 + k)
  | .count, k => k

variable [Scale]

/-- A sequences-level bit budget. -/
def FewBits {B : ℕ → Type*} (d : ℝ) (pool : (i : ℕ) → Finset (B i))
    (m : PoolCharge := .bits) : Prop :=
  (fun i => m.fee (pool i).card) ≼ scalePower d

/-- Coverage by a cheap common pool, with a customized criterion
`R x b` meaning that `b` can serve as decoder data for `x`. -/
def Decodes {X : Type*} {B : ℕ → Type*} (d : ℝ) (R : X → (∀ i, B i) → Prop) (S : Set X)
    (m : PoolCharge := .bits) : Prop :=
  ∃ pool : (i : ℕ) → Finset (B i), FewBits d pool m ∧
    ∀ x ∈ S, ∃ b, (Ev i, b i ∈ pool i) ∧ R x b

/-- A set covered using at most `n^(d+o(1))` bits (up to integer rounding).
Use stricter option `.count` to budget that many **entries** instead. -/
def LowBits {X : Type} {X₀ : ℕ → Type} [Model X X₀] (d : ℝ) (S : Set X)
    (m : PoolCharge := .bits) : Prop :=
  Decodes d (fun x y => Represents y x) S m

end Entropy

end

end OAI.Analysis.AsymptoticField
