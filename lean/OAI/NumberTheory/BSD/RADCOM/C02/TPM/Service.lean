module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Table

namespace OAI.NumberTheory.BSD.RADCOM.TPM

public theorem assemble (h₁ : BoardTheorem) (h₂ : TableTheorem) : Theorem :=
  ⟨h₁, h₂⟩

end OAI.NumberTheory.BSD.RADCOM.TPM
