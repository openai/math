module

public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
import OAI.NumberTheory.Langlands.ArchGL.ClosureFactors
import OAI.NumberTheory.Langlands.ArchGL.ClosureBridge
import OAI.NumberTheory.Langlands.ArchGL.ClosureOperations
import OAI.NumberTheory.Langlands.ArchGL.Irreducibility

namespace OAI.NumberTheory.Langlands.ArchGL

public theorem haveWellDefined : WellDefined := by
  exact @wellDefined haveFactors haveBridge haveOperations haveIrreducibility

end OAI.NumberTheory.Langlands.ArchGL
