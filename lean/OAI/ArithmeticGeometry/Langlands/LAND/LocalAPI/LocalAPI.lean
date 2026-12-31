module

public import OAI.ArithmeticGeometry.Langlands.LAND.BeamAPI
public import OAI.ArithmeticGeometry.Langlands.LAND.Slot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-! # Local metric system input to slot elimination -/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands
open ArithmeticIntersections Measurements

variable [Serre.Available.{0}] [LMS.RevalueAPI.{0}]

def LocalAPI : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : Ribbon C)
    {R : Arith} [R.Full] {v : R.Place} (e : v.Eval) (F : TFun C R.N),
    Tempered J → F.Exact → (∀ X, len R.N (F X) = len C X) →
      e.system.Pure → Slot.Supply e.system E → HasLight C E

end OAI.ArithmeticGeometry.Langlands.LAND
