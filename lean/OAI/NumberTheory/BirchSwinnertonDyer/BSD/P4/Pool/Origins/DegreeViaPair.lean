module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Metric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Coupled

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Origins

open Common

variable (B : Basin) {P : Pool B.toContext} {Y : GS ℚ} [Y.IsSplitSemiAV]
    (o : Origins P Y)

theorem hasSum_degree_via_pair (η : Hodge Y) (h : η ≠ 0) :
    HasSum (fun v => -Real.log (o.gauge v η)) (B.degree Y) :=
  let c := P6.Star.coupled_five
  (o.hasSum_iff B η h _).mpr
    (B.lambda_summed_of_gm (B.lambda_gm_pair (by simp [c.zero, c.one]) c.geom) Y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Origins
