module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailTensorInst
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor

/-!
# Applicability to the local model given by central arithmetic torsion

All category parameters required by `transverse_formal`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

public theorem Place.local_for_transverse {R : Arith} (v : R.Place) [v.Central] :
    QLinear v.Tors ∧ (Complete R → LengthComplete v.Tors) ∧ Nonempty (TailTensor v.Tors) := by
  have := SlopeTensor.proved R
  exact ⟨inferInstance,(fun _ => inferInstance),⟨inferInstance⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
