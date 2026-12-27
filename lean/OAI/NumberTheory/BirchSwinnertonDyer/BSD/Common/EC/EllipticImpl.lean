module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Class
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Endpin

/-!
# Combining diagonal and off-diagonal indices
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open P6 P4

private lemma sep (p : Nat.Primes) (f : Nat.Primes → ℚ) (hf : ∀ q, f q ≠ 0)
    (S : Finset Nat.Primes) :
    padicValRat p (∏ q ∈ S, f q) = ∑ q ∈ S, padicValRat p (f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h,
      padicValRat.mul (hf q) (Finset.prod_ne_zero_iff.mpr (fun q _ => hf q)), ih]

variable (E : EC ℚ) (n : ℕ) (hn : 2 ≤ n)
    (S : Finset Nat.Primes) (p : Nat.Primes) (hp : p ∈ S)
include hn hp

theorem local_determinant_impl :
    (E.cof.shift n).feeP p ((SampleSeed.ell E).bp n p) +
        ∑ q ∈ S.erase p, (E.cof.shift n).feeAway p q =
      padicValRat p ((∏ q ∈ S, E.pFactor q n) /
        ((∏ q ∈ S, E.pFactor q (-(n : ℤ))) *
          (E.conductor : ℚ)^n * (n - 1).factorial * n.factorial)) := by
  rw [E.fee_diag n hn]
  let f (q : Nat.Primes) := E.pFactor q n
  let g (q : Nat.Primes) := E.pFactor q (-(n : ℤ))
  have hf q : f q ≠ 0 := (SampleSeed.ell E).compatible.pFactor_ne_zero q (by omega)
  have hg q : g q ≠ 0 := (SampleSeed.ell E).compatible.pFactor_ne_zero q (by omega)
  have nf : ∏ q ∈ S, f q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => hf q
  have ng : ∏ q ∈ S, g q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => hg q
  have nc : (E.conductor : ℚ)^n * (n - 1).factorial * n.factorial ≠ 0 := by
    have := E.conductor_pos
    positivity
  have away : ∑ q ∈ S.erase p, (E.cof.shift n).feeAway p q =
      ∑ q ∈ S.erase p, (padicValRat p (f q) - padicValRat p (g q)) :=
    Finset.sum_congr rfl fun _ h => E.feeAway (Finset.mem_erase.mp h).1.symm n hn
  rw [away, Finset.sum_sub_distrib, mul_assoc (∏ q ∈ S, g q), mul_assoc (∏ q ∈ S, g q),
    padicValRat.div nf (mul_ne_zero ng nc), padicValRat.mul ng nc, sep p f hf, sep p g hg,
    ← S.add_sum_erase (fun q => padicValRat p (f q)) hp,
    ← S.add_sum_erase (fun q => padicValRat p (g q)) hp]
  dsimp only [f,g]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
