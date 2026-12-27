module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Metric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.RoseDegree

/-!
# Hodge degree in the relative comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Origins
open Common

variable (B : Basin) {P : Pool B.toContext} {Y : GS ℚ} [Y.IsSplitSemiAV]
    (o : Origins P Y)

theorem hasSum_shift_degree (b) : HasSum (o.shift b) (B.degree Y) :=
  (o.hasSum_shift_iff B b _).mpr (B.lambda_summed_of_gm B.lambda_gm_summed Y)

/-- In any basin, for any pool and origin models, degree agrees
with minus total log norm of a generator of the Hodge line. -/
theorem hasSum_degree (η : Hodge Y) (h : η ≠ 0) :
    HasSum (fun v => -Real.log (o.gauge v η)) (B.degree Y) :=
  (o.hasSum_iff B η h _).mpr (B.lambda_summed_of_gm B.lambda_gm_summed Y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Origins
