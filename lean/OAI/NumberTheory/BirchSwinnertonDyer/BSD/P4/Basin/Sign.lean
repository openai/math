module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation.Donation


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open Common

theorem lambda_positive (B : Basin) (A : AV ℚ) : Lambda.Plus (B.lambda A.toGS) := by
  exact Donation.plus _ B (Donation.eventually_av A)

theorem lambda_positive_gm (B : Basin) : Lambda.Plus (B.lambda (GS.Gm ℚ)) := by
  exact Donation.plus _ B Donation.eventually_gm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
