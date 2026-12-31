module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Auditor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.AuditImpl
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Pour
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.CloseOpening
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial

/-!
# Closing audits
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco

open LatticeModifications

theorem auditor_closed : AuditorLaw := by
  have := DG.roofLaw
  have := reservoir_impl
  have := haveCanvasLaw
  have := haveCastLaw
  have := DayLaw.proved
  have := PIT.Forge.DialLaw.proved
  have := Cache.PlusLaw.proved
  apply auditImpl
  intro K T I S x U m t E R M G o h p s g τ fee a b l q
  have w := Cache.PlusLaw.opens a q τ.mask
  exact ⟨w.fiscal b, w.wrap⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco
