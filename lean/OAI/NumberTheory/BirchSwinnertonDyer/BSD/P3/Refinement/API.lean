module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Portrait

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Engrave

/-! The portrait of the clock. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open P2 SharedCat Timepiece.Escapement
open scoped RankMetric

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)

noncomputable def portrait {I : Type} [Fintype I] [LinearOrder I] (B : Block z I) :
    Portrait M n B := by
  exact Imprint.develop M n B

theorem clock_good :
    (M.clock n).IsCountablyAdditive ∧ M.clock n (Set.Ico 0 (Phase.period p)) = 1 := by
  exact clock_data M n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
