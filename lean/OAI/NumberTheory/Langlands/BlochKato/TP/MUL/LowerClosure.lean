module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.LowerAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.LowerProof

/-!
Closure for MUL lower.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

theorem lowerAPI : LowerAPI := by
  intro K _ _ _ _ _ _ _ _ R A I h q rig kit face c air panel board m b
  have := rig.grid
  exact (getOverture rig kit h c air board).program h face q b

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
