module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SimpleReduction.SimpleReduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SimpleResult


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
open Filter

/-- Almost every p-primary part of Sha is finite. -/
theorem eventually_finite_sha_primary (A : AV ℚ) :
    ∀ᶠ p in cofinite, Finite (A.ShaPrimary p) := by
  exact FullSha.SimpleReduction.wide_rat
    (FullSha.surface_reduce (fun _ X => FullSha.SimpleReduction.Wide X.toGS)
      (fun X => FullSha.SimpleReduction.wide_of_missing X.A (FullSha.simple_result X))) A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
