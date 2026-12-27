module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.EffectiveAvail

/-! # Clearance for an effective letter at a single finite precision -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2

namespace Sense

def effectCost (p : Nat.Primes) : ℝ :=
  (p : ℝ) ^ 2 * Real.log p / (p - 1 : ℝ)

lemma effectCost_nonneg (p : Nat.Primes) : 0 ≤ effectCost p := by
  have : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have : (0:ℝ) < p - 1 := sub_pos.mpr (by exact_mod_cast p.prop.one_lt)
  unfold effectCost
  positivity

def effectFee (p : Nat.Primes) (n : ℕ) (c : ℝ) : Pole :=
  (n * effectCost p * Real.exp c) • Pole.atBase (.finite (ratPlace p))

lemma effectFee_nonneg (p : Nat.Primes) (n : ℕ) (c : ℝ) : 0 ≤ effectFee p n c := by
  have := effectCost_nonneg p
  exact smul_nonneg (by positivity) (Pole.atBase_nonneg _)

lemma effectFee_pin (p : Nat.Primes) (n : ℕ) (c : ℝ) : (effectFee p n c).IsPin := by
  exact (Pole.isPin_atBase _).smul _

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
