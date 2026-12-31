module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AccoladeLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Encore

/-!
# Plaudits from dossier
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas


open LatticeModifications Supply Emission
open scoped MotionKit

lemma accoladeLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N]
    [MotionKit] [BareLaw] [DriveLaw N] [CurtainLaw N] [Fabric N] [SampleMileage N] :
    AccoladeLaw N where
  award s fair h visitor := {
    hum := h
    rings := fun ex => s.up.ringing ex.paid.ok ex.eligible ex.outer.nonempty ex.le.1
    reprise := fun ex c d hd A i => by
      obtain ⟨_,_,_,v,t,l,e,g,r⟩ := visitor d hd
      exact Payroll.wideReprise s h fair ex v t l e g r c hd A i
    funds := fun ex _ le r _ _ hh hn =>
      Payroll.wideFunds s h fair ex le r hh hn
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas
