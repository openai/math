module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.TwinAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Daybreak
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday.Shine
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.ShaderMul

/-!
# High-width Tate synchronization
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem twinAPI : TwinAPI K := by
  apply of_daybreak
  intro _ _ _ _ _ S _ _ p _ D k T O g c tate _ ag band seated coffee
  exact Noonday.noon coffee seated band (fun h => ENV.Shader.rise_ofKit_tate tate h 0 0) ag.plateau

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
