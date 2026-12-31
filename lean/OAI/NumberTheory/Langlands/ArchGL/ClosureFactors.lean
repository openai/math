module

public import OAI.NumberTheory.Langlands.ArchGL.Compare
import OAI.NumberTheory.Langlands.ArchGL.ArchGLFactors
import OAI.NumberTheory.Langlands.LocalTateClosure

namespace OAI.NumberTheory.Langlands.ArchGL

public theorem haveFactors : Factors := by
  exact @factors localTate

end OAI.NumberTheory.Langlands.ArchGL
