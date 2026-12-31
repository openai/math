module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.ServiceProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseHall
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.BookClose

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Emission PIT

theorem ServiceAPI.proved : ServiceAPI := by
  have := haveCastLaw
  have := haveCanvasLaw
  have := haveHallLaw
  have := DayLaw.proved
  have := bareDepotLaw
  have := Lab.BookLaw.proved
  have := CanvasLaw.sealLaw
  exact serviceAPI

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
