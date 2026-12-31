module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.BrakeHigh
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.BrakeHighProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.LookClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.DrumClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Closure

/-!
Era brake closure.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

theorem brake_high : BrakeHigh := by
  intro F _ _ g _ _ _ _ _ _ _ _ W S h hs c d I U i f
  have := Jewel.drumLaw
  have := Jewel.jubileeLaw
  exact held_high d i f look_law brake_law

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
