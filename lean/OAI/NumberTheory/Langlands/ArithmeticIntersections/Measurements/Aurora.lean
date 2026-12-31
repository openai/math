module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ObsFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Crest

/-! # An observable flat in a frame extension -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable [Serre.Available.{0}]

/-- Observation of a crest in an exact extension of
a ranked limit category. -/
def Aurora (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (I : Type) (c : Clock I) (J : Ribbon C) (hJ : Tempered J)
    (D : Ac.{0}) (_ : Tensor D) (_ : Abel D) (_ : Measured D)
    (_ : LengthComplete D) (_ : TensorMeasured D) (G : TFun (Watch c C) D),
    G.Exact ∧ (∀ X, len D (G X) = len _ X) ∧ Nonempty (Crest ((Frame.obs c J hJ).push G) E)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
