module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ChamberGradeProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
Closure for PP chamber grades and tensor compatibility.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem ChamberGrade.proved : ChamberGrade where
  laws {R} _ _ e := by
    have := TraceKit.proved R
    exact e.hasGradeLaws

theorem RedSpTensor.proved : RedSpTensor where
  ppSp_cyl' _ _ s _ a b B {A} p := by
    rw [genTensor_cyl]
    have h := s.sp_lft a b A B p
    rw [Sb.tensor_top] at h
    exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
