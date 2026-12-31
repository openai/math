module

public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
import OAI.NumberTheory.Langlands.ArchGL.Mira.MirabolicMain
import OAI.RepresentationTheory.Langlands.CellClosure
import OAI.RepresentationTheory.Langlands.TowerClosure

namespace OAI.NumberTheory.Langlands.ArchGL

open RepresentationTheory.Langlands

public theorem haveIrreducibility : Irreducibility := by
  let := hasArchTower
  let := hasArchCell
  exact ⟨Mira.irred⟩

end OAI.NumberTheory.Langlands.ArchGL
