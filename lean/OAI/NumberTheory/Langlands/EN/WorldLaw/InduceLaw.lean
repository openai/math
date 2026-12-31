module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.GoodCost

/-! # A criterion for the world axioms -/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

/-- World axioms from the curvature/height requirements plus additivity
and invariance of height, with calibration on anchors. -/
theorem WorldLaw.of_goodHeight {K : LabelKit} {V : Type} (W : World K V)
    [IsCone W.gen]
    (h : ∀ A, GoodHeight W.wt W.height (fun p => (W.sunAt p).atLab A))
    (ha : ∀ A t, W.height (anchor W.gen A t) = 0)
    (hp : ∀ {A B : Lab K} (e : Gate A B) x, W.height (push e x) = W.height x)
    (ht : ∀ {A B} (x : State W.gen A) (y : State W.gen B),
      W.height (x ⊗ₑ y) = W.height x + W.height y) :
    WorldLaw W where
  cone := inferInstance
  wt_nonneg := (h K.unit).wt_nonneg
  height_nonneg := (h _).nonneg
  height_zero A := (h A).zero
  height_lsc A := (h A).lsc
  height_hom := (h _).hom
  height_push := hp
  height_tens := ht
  height_warm {A} x t := by
    have le (x : State W.gen A) (t) : W.height (warm x t) ≤ W.height x := by
      have a := (h A).goodCost.coneAdd_le x (anchor W.gen _ t)
      rwa [coneAdd_anchor, ha, add_zero] at a
    refine le_antisymm (le ..) ?_
    simpa only [warm_neg] using le (warm x t) (-t)
  convex A := (h A).convex

end OAI.NumberTheory.Langlands.EN
