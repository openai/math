module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Returns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Roll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Carry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LatPair
import OAI.NumberTheory.Langlands.Base.HaveHome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure

/-!
# Transport closures
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith

attribute [local instance] GoodModelAPI.proved Base.haveRefuge

private theorem orbit : OrbitAPI where
  win_shift br := by
    intro _ _ q _ _ _ _ _ _ _ _ X Y h
    apply (br.grow q _ _ X).unique
    rw [funext h]
    exact (br.grow q _ _ Y).move _

attribute [local instance] orbit

theorem RollingAPI.proved : RollingAPI := rolling

theorem CarryingAPI.proved : CarryingAPI := carrying

theorem ReturningAPI.proved : ReturningAPI :=
  letI := CarryingAPI.proved
  returning

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
