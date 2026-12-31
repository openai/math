module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Law
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Surge
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BladeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-! # Caravel closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open LatticeModifications

public theorem law : Law := by
  let := Price.initialAPI_closed
  let := BUP.law_closed
  let := Lab.bookLaw
  let := Emission.bladeLaw
  let := Emission.bareDepotLaw
  let := sealLaw
  let := DayLaw.proved
  exact survives

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
