module

public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Tensor subobjects in arithmetic categories
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

instance : TensorRightExact R.C where
  tLeft_rightExact := R.rightExact_left
  tRight_rightExact := R.rightExact_right

theorem Bundle.fiber_tensor (A B : R.Bundle) (U : Sb A.obj) (V : Sb B.obj) :
    (A.tensor B).fiber (U.tensor V) = (A.fiber U).tensor (B.fiber V) := by
  rw [fiber, R.ηT.sub_tensor R.exact.rightExact, ← Mor.seq_push, mul_iso_tensor, Sb.push_tensor]
  rfl

theorem Bundle.Rational.tensor {A B : R.Bundle} {X : A.Cut} {Y : B.Cut}
    (hx : A.Rational X) (hy : B.Rational Y) : (A.tensor B).Rational (X.tensor Y) := by
  obtain ⟨U, rfl⟩ := hx
  obtain ⟨V, rfl⟩ := hy
  exact ⟨U.tensor V, Bundle.fiber_tensor ..⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
