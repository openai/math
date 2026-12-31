module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

/-!
# Raw materials for Worlds (P9)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections

/-- Bundled FF and marker inputs common to all levels.
In applications the registers here are at rate one. -/
structure Stock (R : Arith) where
  spindle : Mixed.Spindle R
  regs : Regs finiteKit.groupoid R

end OAI.NumberTheory.Langlands.BlochKato
