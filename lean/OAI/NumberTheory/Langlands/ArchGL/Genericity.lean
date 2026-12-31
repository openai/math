module

public import OAI.NumberTheory.Langlands.ArchGL.GenericAPI
import OAI.NumberTheory.Langlands.ArchGL.ClosureBridge

namespace OAI.NumberTheory.Langlands.ArchGL

public theorem haveGenericity : Genericity := by
  exact @genericity haveBridge

end OAI.NumberTheory.Langlands.ArchGL
