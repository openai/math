module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.KitSource
public import OAI.NumberTheory.Langlands.MonodromyAPI
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.ArithmeticGeometry.Langlands.Sen.TateZeroClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Assemble

/-!
## Source for BKF transport

Canonical closure, assuming period monodromy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands

open scoped FF.Canonical Period.Canonical

theorem source [PeriodMonodromy] : Source := by
  let := Sen.tateH0
  exact assemble

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
