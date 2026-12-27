module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Reserve


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open Common P4 Interpolation

variable (E : EC ℚ)

theorem ell_frost (n : ℕ) (hn : 0 < n) (p : Nat.Primes) :
    ((ell E).obj n).Frost p := by
  exact E.frost hn p

theorem ell_mark (n : ℕ) (hn : 0 < n) :
    ∃ s : Symbol ((ell E).obj n), s.Backed ∧ s.BK ∧ star s.arch ≠ s.arch := by
  exact E.example_mark hn

theorem ell_exists_bk (n : ℕ) (hn : 0 < n) :
    ∃ ms : (ell E).coeff.ι → Symbol ((ell E).obj n),
      (∀ i, (ms i).Backed) ∧ (∀ i, (ms i).BK) ∧ (ell E).period n ms ≠ 0 := by
  exact E.example_marks hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
