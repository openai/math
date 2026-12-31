module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick.TiltRun
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure

/-!
# Tilt realization closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem HaveStepSeq.proved : HaveStepSeq := by
  refine ⟨fun {R} _ v h => ?_⟩
  have := HaveCanSpec.proved
  let r : TiltTrick.Road R := ⟨v,h,fun i => (v i).canSpec,fun _ => inferInstance⟩
  exact r.walk_seq

theorem HaveTiltSeq.proved : HaveTiltSeq := by
  have := HaveStepSeq.proved
  exact .of_step

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
