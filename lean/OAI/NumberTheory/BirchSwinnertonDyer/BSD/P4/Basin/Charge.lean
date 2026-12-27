module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.J
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open Common

/-- Class of Lie displacement along J. -/
noncomputable def lambda (B : Basin) (Y : GS ℚ) [Y.IsSplitSemiAV] : Lambda.Class :=
  B.pool.charge Y

/-- Real-valued degree. The projection is fixed; on summable families this
just reads their sum. -/
@[expose] def degree (B : Basin) (Y : GS ℚ) [Y.IsSplitSemiAV] : ℝ :=
  Lambda.real (B.lambda Y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
