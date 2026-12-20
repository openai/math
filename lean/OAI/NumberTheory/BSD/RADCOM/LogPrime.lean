module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM

def logPrime (p : Nat.Primes) : ℝ := Real.log p.val

def pWeight (p : Nat.Primes) : ℝ := logPrime p / p.val

lemma logPrime_pos (p : Nat.Primes) : 0 < logPrime p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

lemma pWeight_pos (p : Nat.Primes) : 0 < pWeight p :=
  div_pos (logPrime_pos p) (by exact_mod_cast p.property.pos)

@[simp] lemma exp_logPrime (p : Nat.Primes) : Real.exp (logPrime p) = p.val :=
  Real.exp_log (by exact_mod_cast p.property.pos)

lemma tendsto_logPrime : Tendsto logPrime cofinite atTop :=
  Real.tendsto_log_atTop.comp <| tendsto_natCast_atTop_atTop.comp <|
    Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite

lemma finite_logPrime_le (b : ℝ) : {p | logPrime p ≤ b}.Finite := by
  simpa using eventually_cofinite.mp (tendsto_logPrime.eventually (eventually_gt_atTop b))

end OAI.NumberTheory.BSD.RADCOM
