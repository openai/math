module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACTally
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally.TallyLower

/-! Additional reading of joint lengths in terms of actual counts. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

theorem tallyTheorem : TallyTheorem := by
  exact Tally.result

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
