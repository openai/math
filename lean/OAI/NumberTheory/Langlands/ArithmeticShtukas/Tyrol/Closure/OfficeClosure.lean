module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Office
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.CloseSpark
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BerthClose
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.OfficeProof

/-! # OfficeLaw closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications

attribute [local instance]
  haveCanvasLaw
  haveCastLaw
  Teller.Close.berth
  Chord.playLaw
  Teller.haveSparkLaw
  havePackLaw
  Test.rfLaw

theorem Closure.officeLaw : OfficeLaw := by
  exact Tyrol.officeLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
