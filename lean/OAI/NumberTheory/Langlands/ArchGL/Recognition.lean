module

public import OAI.NumberTheory.Langlands.ArchGL.RecognizeAPI
import OAI.NumberTheory.Langlands.ArchGL.ClosureFactors
import OAI.NumberTheory.Langlands.ArchGL.ClosureBridge
import OAI.NumberTheory.Langlands.ArchGL.TwistProperties
import OAI.NumberTheory.Langlands.ArchGL.Correspondence
import OAI.RepresentationTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.ArchRS.IndependentClosure

namespace OAI.NumberTheory.Langlands.ArchGL

open RepresentationTheory.Langlands

public theorem haveRecognition : Recognition := by
  exact @recognition haveFactors haveBridge haveTwistProperties haveCorrespondence
    principalDense ArchRS.gammaIndependent

end OAI.NumberTheory.Langlands.ArchGL
