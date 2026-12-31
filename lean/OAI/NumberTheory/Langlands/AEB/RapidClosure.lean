module

public import OAI.NumberTheory.Langlands.AEB.API
import OAI.NumberTheory.Langlands.AEB.Rapid.Smoothing
import OAI.NumberTheory.Langlands.CuspClosure
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.NumberTheory.Langlands.MGL.ArchClosure
import OAI.LieTheory.Langlands.HaarClosure
import OAI.NumberTheory.Langlands.HeightSum

public section

namespace OAI.NumberTheory.Langlands.AEB

open LieTheory.Langlands

theorem haveBridge (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] :
    HaveBridge n F := by
  have := MGL.haveArchDecay F
  have := haveAutoApprox
  have := hasFiniteVolume
  have := cuspDecay
  have := haveUnipotentDHaar F
  exact Rapid.bridge (MGL.exists_summable_height n F)

end OAI.NumberTheory.Langlands.AEB
