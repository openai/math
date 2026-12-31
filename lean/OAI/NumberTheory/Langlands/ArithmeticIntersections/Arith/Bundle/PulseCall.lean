module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd

/-!
# Call and put on an interval of rational cuts (definitions)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac
variable {R : Arith}

variable (A : R.Bundle)

/-- Cut call at strike t, on an interval of rational cuts. -/
def cc (X Y : A.Cut) (t : ℝ) : ℝ :=
  R.capacity (-t) ((A.sat X).proj.push (A.sat Y)).obj

/-- Cut put at strike t, on an interval of rational cuts. -/
def put (X Y : A.Cut) (t : ℝ) : ℝ :=
  A.cc X Y t - (A.rd Y - A.rd X - t * (rk Y - rk X))

/-- Mean of cut call and put. -/
def flutter (X Y : A.Cut) (t : ℝ) : ℝ := (A.cc X Y t + A.put X Y t) / 2

def strike (t : ℝ) (X : A.Cut) : ℝ := t * rk X - A.rd X

/-- Descent potential with storage cut `U` and evolving tape cut `X`. -/
def equity (B : R.Bundle) (β : ℝ) (U : (A.tensor B).Cut) (X : A.Cut) : ℝ :=
  (A.tensor B).strike β (U ⊔ X.tensor ⊤) - A.strike β X / 2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
