module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Board
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.Logic.Langlands.Deliver
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.BoardResult

/-! # BoardLaw closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

attribute [local instance]
  DG.moritaLaw
  _root_.OAI.NumberTheory.Langlands.LatticeModifications.haveMintLaw

theorem Closure.boardLaw : BoardLaw := by
  exact Wedge.boardLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
