module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Gates
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.NoonBase
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionEndClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Home

/-! Lane 1 -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

public theorem eventually_income : ∀ᶠ t in season, t.Each Estate.Income := by
  filter_upwards [executed, comfort] with t hs hc
  have := t.hasDonors
  exact fun p b e => ⟨hs.sunny, Estate.motionLaw _, hc p b e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
