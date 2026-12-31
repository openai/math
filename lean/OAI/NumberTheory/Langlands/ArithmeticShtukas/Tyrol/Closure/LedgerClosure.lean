module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Budget
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CureProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SquareProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseTill
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CarryProof
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CloseSlab
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CoeffProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunnyClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.LedgerProof
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-! # LedgerLaw closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications

attribute [local instance]
  PIT.GlimmerAPI.proved
  BUP.law_closed
  PIT.ReliefAPI.byGlimmer
  PIT.squareAPI
  PIT.cureAPI
  havePushLaw
  Test.tariffLaw
  Test.slabLaw
  Price.InitialAPI.proved
  tillLaw
  Lab.bookLaw
  Test.coeff
  Test.carry
  DG.roofLaw
  PIT.Upper.close
  Test.operatorLaw
  Test.pianoLaw
  Price.brody_closed

theorem Closure.ledgerLaw : LedgerLaw := by
  exact Tyrol.ledgerLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
