module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.FromBinary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.SplitBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SampleGiven
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen

/-!
Split samples, Tate and Gaussian.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
open P4 Interpolation

theorem q_eq_one (d : Bool) (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S)
    {n : ℕ} (hn : 0 < n) : (Y d).q B S n = 1 := by
  exact (Y d).q_of_realizes B (here d hs) (B.degree_gm_zero_at S hs) (realizes d B hs) hn

theorem computes (d : Bool) (n : ℕ) (ms : (Y d).coeff.ι → Symbol ((Y d).obj n))
    (hn : tested d n) (hb : ∀ i, (ms i).Backed) (hd : (Y d).period n ms ≠ 0)
    {S : Finset Nat.Primes} (hS : (Y d).Supports S) :
    Computes 1 ‖((Y d).euler.without S).L n‖ ((Y d).period n ms)
      ((Y d).valuation n ms S) := by
  apply (Y d).fallback hS
  intro T ht
  rw [← q_eq_one d Basin.chosen ht.1 hn.1]
  exact (Y d).computes_given n ms hn.major hb hd (exists_full d n hn)
    ht Basin.chosen (by intro _ h; cases d <;> cases h) S hS

/-- Exact value for the split mark, with period made explicit. -/
theorem value (d : Bool) (n : ℕ) (hn : tested d n)
    {S : Finset Nat.Primes} (hS : (Y d).Supports S) :
    Computes 1 ‖((Y d).euler.without S).L n‖ ((2 * Real.pi) ^ (n+1))
      ((Y d).valuation n (splitLoop d n) S) := by
  obtain ⟨b,c⟩ := period_split d n hn
  rw [← c]
  exact computes d n _ hn b (by rw [c]; positivity) hS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
