module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePrimeDistribution.Prime

/-! Closures for upstream contact and prime inputs. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem gamePrime : HavePrimeDistribution := by
  exact HavePrimeDistribution.proved

theorem gameLevelContact : HaveLevelContact := by
  exact HaveContact.proved.toHaveLevelContact

attribute [local instance] gameLevelContact

theorem gameMarginal {B : Base} [B.Valid] (T : Tower B) [T.Valid] : ContactMarginal T.K := by
  let := HaveContact.proved
  infer_instance

end OAI.NumberTheory.Langlands.FundamentalCurve
