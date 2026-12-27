module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job.Summons
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tailor

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log
open scoped NNReal

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {α I : Type}
    {b : Budget α} [Finite I] [LinearOrder I]

theorem arms (C : Catalog R M n) (j : Job R M n b I (.ordinary R)) (L : ℝ≥0) :
    Arms C j L := by
  let := Fintype.ofFinite I; exact Job.tailoring C j L

theorem throughArms {S : Drapery R} (C : Catalog R M n)
    (j : Job R M n b I S) (h : j.Backing C) (L : ℝ≥0) :
    Arms C j L := by
  let := Fintype.ofFinite I; exact Job.outfit C j L h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
