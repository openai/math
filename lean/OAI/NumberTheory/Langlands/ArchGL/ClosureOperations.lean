module

public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
import OAI.NumberTheory.Langlands.ArchGL.ArchGLOperations
import OAI.RepresentationTheory.Langlands.TowerClosure

namespace OAI.NumberTheory.Langlands.ArchGL

open RepresentationTheory.Langlands

public theorem haveOperations : Operations := by
  exact @operations_of hasArchTower

end OAI.NumberTheory.Langlands.ArchGL
