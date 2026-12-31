module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Turn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Test
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Resolution
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.ClosingClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CouloirClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-! # Reversibility at paid stations, given the two-hedge solver -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

public theorem alignerKit [s : TwinSolver] : AlignerKit := by
  exact @alignerKit_open _root_.OAI.NumberTheory.Langlands.LatticeModifications.sealLaw _root_.OAI.NumberTheory.Langlands.LatticeModifications.haveCastLaw _root_.OAI.NumberTheory.Langlands.LatticeModifications.haveCanvasLaw closingSummons corniceKit s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
