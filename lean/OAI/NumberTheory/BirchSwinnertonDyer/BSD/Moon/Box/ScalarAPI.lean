module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EchoCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace.Read

/-!
# Scalar trace formula on curves
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Land

variable {k : Type} [Field k] [Finite k] {p : Nat.Primes} {X Y : Land}

/-- Trace formula on a finite étale cover of an open of the line, unit coefficients. -/
theorem traceFormula_curve (v : (spec k).Inv p)
    {f : X ⟶ Y} {g : Y ⟶ affine Unit (spec k)}
    (hf : Et f) (hf' : FinMap f) (hg : Op g) :
    TraceFormula p (f ≫ g ≫ axis Unit (spec k)) (𝟙 (U p X)) :=
  ScalarTrace.curve v hf hf' hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
