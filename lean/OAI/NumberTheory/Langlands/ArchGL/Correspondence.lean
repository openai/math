module

public import OAI.NumberTheory.Langlands.RecAPI
import OAI.NumberTheory.Langlands.ArchGL.ClosureOperations
import OAI.NumberTheory.Langlands.ArchGL.Irreducibility
import OAI.NumberTheory.Langlands.ArchGL.ClosureBridge
import OAI.NumberTheory.Langlands.ArchGL.ClosureFactors
import OAI.NumberTheory.Langlands.ArchGL.TwistProperties
import OAI.NumberTheory.Langlands.ArchGL.WellDefined
import OAI.NumberTheory.Langlands.ArchGL.Injectivity

namespace OAI.NumberTheory.Langlands.ArchGL

public theorem haveCorrespondence : Correspondence := by
  exact @correspondence haveOperations haveIrreducibility haveBridge haveFactors
    haveTwistProperties haveWellDefined haveInjectivity

end OAI.NumberTheory.Langlands.ArchGL
