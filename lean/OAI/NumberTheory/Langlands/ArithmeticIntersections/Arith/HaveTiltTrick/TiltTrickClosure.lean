module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick.PairedTiltTrick
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-!
# Tilt trick closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem HaveTiltTrick.proved : HaveTiltTrick := by
  refine ⟨fun {R} _ v h => ?_⟩
  have := HaveCanSpec.proved
  let r : TiltTrick.Road R := ⟨v,h,fun i => (v i).canSpec,fun _ => inferInstance⟩
  exact r.ambient

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
