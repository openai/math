module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Indep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Arches.Arches

/-!
Fullness and period for the Tate and Gaussian samples.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
open P4

theorem period_split (d : Bool) (n : ℕ) (hn : tested d n) :
    (∀ i, (splitLoop d n i).Backed) ∧
    (Y d).period n (splitLoop d n) = (2 * Real.pi) ^ (n+1) := by
  exact Arches.period_split d n hn

theorem exists_full (d : Bool) (n : ℕ) (hn : tested d n) :
    ∃ p, ((Y d).obj n).Full p := by
  exact Arches.exists_full d n hn

theorem full (d : Bool) (n : ℕ) (hn : tested d n) (p : Nat.Primes) :
    ((Y d).obj n).Full p := by
  exact (Y d).full_of_exists_full n _ hn.major (period_split d n hn).1
    (Arches.period_ne d n hn) (exists_full d n hn) p

theorem exists_frame (d : Bool) (n : ℕ) (hn : tested d n) :
    ∃ ms : (Y d).coeff.ι → Symbol ((Y d).obj n),
      (∀ i, (ms i).Backed) ∧ (Y d).period n ms ≠ 0 := by
  obtain ⟨b,c⟩ := period_split d n hn
  exact ⟨_, b, by rw [c]; positivity⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
