module
public import OAI.ArithmeticGeometry.Langlands.LAND.BeamDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Aurora

/-! API for Beam elimination. -/

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands

open ArithmeticIntersections.Measurements

variable [Serre.Available.{0}]

@[expose] public def HasLight (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    [QLinear C] (E : Type) [NormedAddCommGroup E] : Prop :=
  ∃ (I : Type) (c : Clock I) (J : Ribbon C) (hJ : Tempered J),
    Luminous (Frame.obs c J hJ) E

@[expose] public def Shines : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    HasLight C E → Aurora C E

end OAI.ArithmeticGeometry.Langlands.LAND
