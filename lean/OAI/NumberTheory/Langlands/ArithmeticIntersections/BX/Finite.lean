module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.RealizationTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveFinite
import OAI.NumberTheory.Langlands.PlaceTowerComp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GoodPull

/-! # Finite-kit corollary -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

theorem haveFinite [Theory] : HaveFinite where
  exists_glift B _ _ := by
    obtain ⟨_, h⟩ := editions
    obtain ⟨D, w⟩ := h B Classical.ofNonempty Classical.ofNonempty
    let P := D.physical
    have : P.lift.Good := w.physical.lift
    refine ⟨_, P.lift.pull (P.atlas 1), inferInstance, fun A => ?_⟩
    exact (w.physical.rate 1 A).trans (one_mul _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
