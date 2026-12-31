module

public import OAI.ArithmeticGeometry.Langlands.LAND.Region
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Mountain
public import OAI.NumberTheory.Langlands.RibbonBasic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# LAND: stable supply of prices of Euclidean widths
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands

open ArithmeticIntersections.Measurements.Directed

def SafeRegion [Serre.Available.{0}] : Prop :=
  ∃ s : Region, s.Closed ∧ (∃ B : Base, B.Valid ∧ s B.R.G) ∧
    ∀ (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C],
      s C →
      (∃ J : Ribbon C, ∀ e, len C (J.obj e) = Real.exp (-e)) ∧
      ∀ d : ℕ, Mountain C (EuclideanSpace ℝ (Fin d))

end OAI.ArithmeticGeometry.Langlands.LAND
