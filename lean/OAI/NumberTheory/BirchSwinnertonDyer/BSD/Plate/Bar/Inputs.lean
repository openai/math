module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.MotionT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bouquet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Invariant

/-!
# Two topological inputs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open Function

theorem cup_tensor (K : Type) [Field K] (D E : Dia TopCat.{0}) (h : D.FiniteType) :
    Bijective ((D.cup E K).liftTensor (D.cup_bilinear E K).balanced) := by
  exact (D.cup_kunneth E K (.inl h)).bijective

theorem invariant_lift {C : Type} [TopologicalSpace C] [TopologicalSpace.MetrizableSpace C]
    [PathConnectedSpace C] (h : IsBouquet C) {D : Dia (TopFam C)} (t : D.ThreadedT)
    {M : Type} [AddCommGroup M] {x : C} (u : (D.fiber x).B M)
    (hu : ∀ p : PathQ x x, t.motionQ M p u = u) :
    ∃ v, D.toFiberT M x v = u := by
  exact t.exists_toFiber_fixed h hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
