module

public import OAI.NumberTheory.Langlands.ArchGL.BlockAPI
import OAI.NumberTheory.Langlands.ArchGL.IsolateMain
import OAI.RepresentationTheory.Langlands.TowerClosure

namespace OAI.NumberTheory.Langlands.ArchGL

open RepresentationTheory.Langlands

public theorem haveIsolate : Isolate := by
  exact @isolate_of hasArchTower

end OAI.NumberTheory.Langlands.ArchGL
