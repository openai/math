module

public import OAI.NumberTheory.Langlands.ArchGL.ArchGLBridge
import OAI.RepresentationTheory.Langlands.TowerClosure
import OAI.RepresentationTheory.Langlands.DualClosure
import OAI.RepresentationTheory.Langlands.CellClosure
import OAI.NumberTheory.Langlands.Arch.PrincipalClosure
import OAI.NumberTheory.Langlands.Arch.ExactClosure
import OAI.NumberTheory.Langlands.ArchGL.ClosureOperations
import OAI.NumberTheory.Langlands.ArchGL.Irreducibility

namespace OAI.NumberTheory.Langlands.ArchGL

open RepresentationTheory.Langlands

public theorem haveBridge : Bridge := by
  exact @bridge hasArchTower hasArchDual hasArchCell Arch.principalWh Arch.exactParInd
    haveOperations haveIrreducibility

end OAI.NumberTheory.Langlands.ArchGL
