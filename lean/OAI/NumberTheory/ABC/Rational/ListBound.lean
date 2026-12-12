module

public import OAI.NumberTheory.ABC.Rational.BaseBounds
public import OAI.NumberTheory.ABC.Scale

/-!
# Length and spacing for a list of exceptional triples

`Forbidden` is our finite-list conclusion, corresponding to Proposition
`rational:finite`. It uses one master scale for the obstruction
constants (`Scale`) and the inputs set up in `Base`.
The initial threshold, list length and spacing ratio are all explicit
given `P : Param`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param

variable (P : Param)

/-- Further lower bound on the digit parameter needed by the obstruction.
We take the digit parameter to be a power of two, to simplify the
choice of channel count. -/
def InScale : Prop :=
  Real.exp ((P.s : ℝ) ^ 225) ≤ P.k ∧ ∃ l : ℕ, P.k = 2 ^ l

/-- Use the Witt length itself as obstruction scale, with `k ^ 6` channels. -/
def scale : Scale where
  S := P.s
  hS := P.s_lower
  n := P.k ^ 6
  hn := one_le_pow₀ (by exact_mod_cast P.one_le_k)

/-- Exclusion bound from §3 (`zBad s (s ^ 6)`). -/
def exclusions : ℕ :=
  (8 * P.s ^ 6) ^ (2 ^ P.s)

/-- Required starting list length. -/
def length : ℕ :=
  (P.k + 1) ^ (3 * P.E) * (P.scale.N + P.exclusions)

/-- Spacing condition in the finite-list argument. -/
def Spaced {n : ℕ} (t : Fin n → Triple) : Prop :=
  ∀ i j, i < j → P.scale.separation * (t i).H ≤ (t j).H

end Param

/-- Finite-list assertion.
There cannot be this many well-spaced exceptional triples above the initial
threshold with the given defect. -/
def Forbidden : Prop :=
  ∀ P : Param, P.InScale →
    ∀ t : Fin P.length → Triple,
      (∀ i, P.Bad (t i)) → ¬ P.Spaced t

end OAI.NumberTheory.ABC.Rational
