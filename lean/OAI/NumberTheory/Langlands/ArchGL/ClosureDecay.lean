module

public import OAI.NumberTheory.Langlands.ArchGL.Decay.DecayAPI
import OAI.NumberTheory.Langlands.ArchGL.ArchGLDecay
import OAI.NumberTheory.Langlands.ArchGL.BlockL2
import OAI.NumberTheory.Langlands.Arch.SharpClosure
import OAI.RepresentationTheory.Langlands.TowerClosure
import OAI.NumberTheory.Langlands.DetTwist

namespace OAI.NumberTheory.Langlands.ArchGL

open RepresentationTheory.Langlands

public theorem haveDecay : Decay := by
  let := hasArchTower
  exact @decay haveBlockL2 Arch.sharpWh ⟨Blocks.lowerInd_detTwist⟩ hasArchTower

end OAI.NumberTheory.Langlands.ArchGL
