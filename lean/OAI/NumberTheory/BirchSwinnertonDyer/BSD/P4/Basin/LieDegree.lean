module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Degree

/-!
# Lie coordinates imply vanishing of displacement classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open Common

theorem lambda_zero (B : Basin) (Y : GS ℚ) [Y.IsSplitSemiAV] : B.lambda Y = 0 :=
  by rw [lambda_eq,Pool.charge_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
