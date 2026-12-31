module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Marker
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Closure.BoardClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.MarkerResult
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! # MarkerLaw closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

attribute [local instance]
  Wedge.Closure.boardLaw
  _root_.OAI.NumberTheory.Langlands.LatticeModifications.haveMintLaw
  DG.moritaLaw
  BUP.law_closed

theorem Closure.markerLaw : MarkerLaw := by
  exact Wedge.markerLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
