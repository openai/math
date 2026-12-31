module

public import OAI.NumberTheory.Langlands.ArchRS.Independent
import OAI.NumberTheory.Langlands.ArchRS.GJ.IndependentProof
import OAI.NumberTheory.Langlands.ArchRS.Toolkit

/-! # Independence of gamma -/

namespace OAI.NumberTheory.Langlands.ArchRS

public theorem gammaIndependent : GammaIndependent := by
  exact @GJ.independentOfToolkit toolkit

end OAI.NumberTheory.Langlands.ArchRS
