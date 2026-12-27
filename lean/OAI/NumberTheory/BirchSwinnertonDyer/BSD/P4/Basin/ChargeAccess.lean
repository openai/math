module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.J
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge

/-!
# Accessor: basin class from its pool
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open Common

variable (B : Basin)

theorem lambda_eq (Y : GS ℚ) [Y.IsSplitSemiAV] :
    B.lambda Y = B.pool.charge Y := by
  rfl

theorem lambda_eq_charge (P : Pool B.toContext) (Y : GS ℚ) [Y.IsSplitSemiAV] :
    B.lambda Y = P.charge Y := by
  rw [B.lambda_eq,B.pool.charge_eq P]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
