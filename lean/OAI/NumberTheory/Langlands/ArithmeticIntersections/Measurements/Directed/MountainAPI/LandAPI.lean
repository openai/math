module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Mountain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Aurora
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interface for extracting prices with Euclidean widths
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

class MountainAPI : Prop where
  extract [Serre.Available.{0}] {C : Ac.{0}} [Tensor C] [QLinear C] [Abel C] [Measured C]
      [TensorMeasured C] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] :
    Aurora C E → Mountain C E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
