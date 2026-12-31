module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure

/-! # BookLaw closure bundle -/

public section

namespace OAI.NumberTheory.Langlands

theorem Price.InitialAPI.proved : Price.InitialAPI := by
  exact Price.initialAPI_closed

theorem BUP.Law.proved : BUP.Law := by
  exact BUP.law_closed

theorem LatticeModifications.Lab.BookLaw.proved : Lab.BookLaw := by
  have := Price.InitialAPI.proved
  have := BUP.Law.proved
  exact Lab.bookLaw

end OAI.NumberTheory.Langlands
