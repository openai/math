module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle.Good.DualClosing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OffsetClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClosureBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClosureLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ColorFinal
import OAI.NumberTheory.Langlands.Base.PalettesBase

/-!
# Dual closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem dualSpindleAPI : DualSpindleAPI := by
  let := Arith.haveGroupingKit
  let := Arith.HaveCanSpec.proved
  let := Arith.HaveTiltTrick.proved
  let := ColorTheory.proved
  refine ⟨?_⟩
  intro B d h
  have := h.emitter
  exact h.laws_of_closes (h.spindle.closes d.E.palGood)

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
