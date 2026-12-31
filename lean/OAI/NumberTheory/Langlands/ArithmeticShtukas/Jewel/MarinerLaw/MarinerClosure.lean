module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.MarinerLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! Passage of brightness through literal samples. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open LatticeModifications

theorem MarinerLaw.proved : MarinerLaw := by
  let := Price.initialAPI_closed
  let := BUP.law_closed
  let := Lab.bookLaw
  let := Emission.bareDepotLaw
  exact ⟨fun b => Brash.passage b Cache.Reef.Sampan.proved⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
