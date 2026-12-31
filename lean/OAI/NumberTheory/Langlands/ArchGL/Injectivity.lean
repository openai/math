module

public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
import OAI.NumberTheory.Langlands.ArchGL.ClosureFactors
import OAI.NumberTheory.Langlands.ArchGL.ClosureBridge
import OAI.NumberTheory.Langlands.ArchRS.IndependentClosure
import OAI.NumberTheory.Langlands.ArchGL.Irreducibility

namespace OAI.NumberTheory.Langlands.ArchGL

public theorem haveInjectivity : Injectivity := by
  exact @injectivity haveFactors haveBridge ArchRS.gammaIndependent haveIrreducibility

end OAI.NumberTheory.Langlands.ArchGL
