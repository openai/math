module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Opens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SampleGiven
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Arches.Arches

/-!
Sample exponent and interpolation, before Lie-degree normalization.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
open P4

variable {S : Finset Nat.Primes}

theorem here (d : Bool) (hs : Guarded S) : (Y d).Here S := by
  refine ⟨hs,?_⟩
  cases d
  · trivial
  · exact fun p hp e => hp ((show p = ⟨2,Nat.prime_two⟩ from Subtype.ext e) ▸ hs.two_mem)

/-- Only a power of two can intervene at a tested sample.
This is where the cyclotomic class number formula enters. -/
theorem binary (d : Bool) (n : ℕ) (hn : tested d n) (B : Basin) (hs : Guarded S) :
    ∃ k : ℤ, (Y d).q B S n = (2:ℝ)^k := by
  exact Arches.binary_of d n hn (here d hs).2 _ <|
    (Y d).computes_given n _ hn.major (period_split d n hn).1 (Arches.period_ne d n hn)
      (exists_full d n hn) (here d hs) B (by intro _ h; cases d <;> cases h) S (here d hs).2

theorem realizes (d : Bool) (B : Basin) (hs : Guarded S) :
    P5.Realizes ((Y d).pot B S) (Y d).euler.L ((Y d).exponent + 1) := by
  exact (Y d).realizes_pow B (here d hs) (d.toNat + 1) 2 (by decide)
    (Filter.Eventually.of_forall fun n => binary d _ (tested_progression d n) B hs)

theorem rose_realizes (B : Basin) (hs : Guarded S) :
    P5.Realizes ((Y true).pot B S) (Y true).euler.L 0 := by
  rw [show (0:ℝ) = (Y true).exponent + 1 from (neg_add_cancel _).symm]
  exact realizes true B hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
