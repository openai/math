module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Calibration

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open Common

/-- Summable displacement for the multiplicative group,
via the Gaussian circle calculation. -/
public theorem lambda_gm_summed (B : Basin) :
    B.lambda (GS.Gm ℚ) = Lambda.inc (B.degree (GS.Gm ℚ)) := by
    obtain ⟨_,hs⟩ := eventually_guarded.exists
    rw [← (Rose.calibrated B hs).shift, Lambda.cl_inc_iff]
    exact Rose.displacement_sum ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
