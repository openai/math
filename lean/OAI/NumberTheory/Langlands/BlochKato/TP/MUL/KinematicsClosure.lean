module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kinematics
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Release
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure

/-! Closure for MUL upper. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

theorem kinematics : Kinematics := by
  exact Kin.release fun R => Pixel.kit R

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
