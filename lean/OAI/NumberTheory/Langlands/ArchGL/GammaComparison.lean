module

public import OAI.NumberTheory.Langlands.ArchGL.RecognizeAPI
import OAI.NumberTheory.Langlands.ArchGL.ClosureFactors
import OAI.NumberTheory.Langlands.ArchGL.ClosureBridge
import OAI.NumberTheory.Langlands.ArchRS.IndependentClosure

namespace OAI.NumberTheory.Langlands.ArchGL

public theorem haveGammaComparison : GammaComparison := by
  exact @gammaComparison haveFactors haveBridge ArchRS.gammaIndependent

end OAI.NumberTheory.Langlands.ArchGL
