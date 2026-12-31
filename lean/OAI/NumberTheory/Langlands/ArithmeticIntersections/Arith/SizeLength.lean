module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Bundling torsion lengths
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith}

/-- Bundle a size as a torsion length. -/
def IsTorsionSize.length {l : R.C → ℝ} (h : IsTorsionSize l) : TorsionLength R where
  toFun := l
  nonneg := h.nonneg
  add := h.add
  tensor X T _ _ := h.tensor (Bundle.of X) T

theorem TorsionLength.isTorsionSize (l : TorsionLength R) : IsTorsionSize l where
  nonneg := l.nonneg
  add := l.add
  tensor A X _ := by
    rw [l.tensor]
    exact congrArg (· * l X) (R.rank_iso A.iso)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
