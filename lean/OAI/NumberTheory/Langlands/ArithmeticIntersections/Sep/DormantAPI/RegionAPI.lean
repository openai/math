module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Gain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog.BuildsCat.Builds
public import OAI.NumberTheory.Langlands.RibbonBasic
public import OAI.ArithmeticGeometry.Langlands.LAND.Region
public import OAI.NumberTheory.Langlands.Valid

/-!
# Dormant coupons (interface)

The arithmetic bears the measured configurations of LAND
in latent form, lasting across categorical enlargements needed later. This theorem
takes as input just that the quizzes can already be scored on the initial single-field
arithmetics.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open ArithmeticGeometry.Langlands

variable [Serre.Available.{0}] [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]

def DormantAPI : Prop :=
  ∀ c : Catalog, FieldGain c.Open →
    ∃ s : LAND.Region, s.Closed ∧ (∃ B : Base, B.Valid ∧ s B.R.G) ∧
      ∀ (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C],
        s C → (∃ J : Ribbon C, ∀ e, len C (J.obj e) = Real.exp (-e)) ∧ c.BuildsCat C

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
