module

public import Mathlib.Data.Nat.Basic

/-!
# Echo resolution selectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

/-- Two variants of Echo assay (to specialize by opening either
the `High` or the `Low` scope). -/
class Burst where
  high : Bool

/-- Fee exponent. -/
def cost [Burst] : ℕ := if Burst.high then 10 else 5

/-- Rate of integer sampling. -/
def tempo [Burst] (p : ℕ) : ℕ := if Burst.high then p ^ 10 else p

/-- Integer sample denominator. -/
def factor [Burst] (p : ℕ) : ℕ := 2 ^ (20 * tempo p)

namespace Low
scoped instance : Burst := ⟨false⟩
end Low

namespace High
scoped instance : Burst := ⟨true⟩
end High

open scoped Low in
lemma cost_low : cost = 5 := rfl

open scoped High in
lemma cost_high : cost = 10 := rfl

namespace Low
attribute [scoped simp] cost_low
end Low

namespace High
attribute [scoped simp] cost_high
end High

open scoped Low in
lemma factor_low (p : ℕ) : factor p = 2 ^ (20 * p) := rfl

open scoped High in
lemma factor_high (p : ℕ) : factor p = 2 ^ (20 * p ^ 10) := rfl

variable [Burst]

lemma le_cost : 5 ≤ cost := by
  unfold cost
  split <;> decide

lemma le_tempo (p : ℕ) : p ≤ tempo p := by
  unfold tempo
  split
  · exact Nat.le_self_pow (by decide) _
  · exact Nat.le_refl _

lemma factor_le (p : ℕ) : 2 ^ (20 * p) ≤ factor p :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (le_tempo p))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
