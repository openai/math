module

public import OAI.NumberTheory.Langlands.UnipPeriodAPI
import OAI.NumberTheory.Langlands.UnipDomain
import OAI.NumberTheory.Langlands.AdeleDomain

/-! Probability normalizations of adelic unipotent quotients. -/

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

public theorem haveUnipotentDHaar (F : Type) [Field F] [NumberField F] :
    HaveUnipotentDHaar F :=
  Adele.HasDomain.haveUnipotentDHaar (Adele.hasDomain F)

end OAI.LieTheory.Langlands
