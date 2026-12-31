module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.RefrainAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.RefrainProof
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open LatticeModifications

public theorem encoreLaw : EncoreLaw := by
  have := Author.Closure.linkKit
  have := Custodian.periodKit
  have := Custodian.printingKit
  exact EncoreLaw.build

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
