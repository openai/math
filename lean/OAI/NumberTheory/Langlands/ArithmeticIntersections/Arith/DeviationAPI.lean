module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Deviation formulas from slope laws
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory

class DeviationAPI : Prop where
  dPlus_integral {R : Arith} [Coherent R] (A : R.Bundle) (x : ℝ) :
    A.dPlus x = ∫ t, max (t-x) 0 ∂A.slope
  dNeg_integral {R : Arith} [Coherent R] (A : R.Bundle) (x : ℝ) :
    A.dNeg x = ∫ t, max (x-t) 0 ∂A.slope
  dAbs_integral {R : Arith} [Coherent R] (A : R.Bundle) (x : ℝ) :
    A.dAbs x = ∫ t, |t-x| ∂A.slope
  dPlus_tensor_le {R : Arith} [Compatible R] (A B : R.Bundle) (x y : ℝ) :
    (A.tensor B).dPlus (x+y) ≤ B.rank * A.dPlus x + A.rank * B.dPlus y
  dNeg_tensor_le {R : Arith} [Compatible R] (A B : R.Bundle) (x y : ℝ) :
    (A.tensor B).dNeg (x+y) ≤ B.rank * A.dNeg x + A.rank * B.dNeg y
  dAbs_tensor_le {R : Arith} [Compatible R] (A B : R.Bundle) (x y : ℝ) :
    (A.tensor B).dAbs (x+y) ≤ B.rank * A.dAbs x + A.rank * B.dAbs y

namespace Bundle
export DeviationAPI (dPlus_integral dNeg_integral dAbs_integral
  dPlus_tensor_le dNeg_tensor_le dAbs_tensor_le)
end Bundle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
