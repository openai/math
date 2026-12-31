module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-! Evaluation lengths of ranges with an extra bundle factor. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open MeasureTheory

variable {R : Arith} {v : R.Place} {X Y : R.C}

theorem Eval.len_range_tensor (e : v.Eval) (A : R.Bundle)
    (f : Mor X Y) (hy : v.IsLocal Y) :
    e.len (A.obj ◁ₐ f).range.obj = A.rank * e.len f.range.obj := by
  have eq : e.len (A.obj ◁ₐ f).range.obj = e.len (A.obj ⊗ₒ f.range.obj) := by
    rw [← e.eLength_toReal, ← e.eLength_toReal]
    exact congrArg ENNReal.toReal
      (e.eLength.precomp_rk (R.exact_left A.obj) f).symm
  rw [eq]
  exact e.len_tensor A (hy.of_monic f.range.incl_monic)

theorem len_range_tensor (A : R.Bundle)
    (f : Mor X Y) (hy : v.IsLocal Y) :
    v.len (A.obj ◁ₐ f).range.obj = A.rank * v.len f.range.obj := by
  rw [← v.integral_len ((hy.tensor_left A.obj).of_monic (A.obj ◁ₐ f).range.incl_monic),
      ← v.integral_len (hy.of_monic f.range.incl_monic), ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun e => Eval.len_range_tensor e A f hy)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
