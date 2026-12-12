module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.StepComparison
import OAI.AlgebraicGeometry.ZilberPink.Jet.Orbit.Shift

/-!
# JetComparison via Jet
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid Band

lemma drops : ∀ᵂ M, ∀ [BandRules M], JetComparison M := by
  eventually M =>
  intro _
  constructor
  · intro I J _ _ _ _ K x y m l h
    refine ‡pMap_eq l (fun i j => ?_)
    rw [asMat_apply,asMat_apply]
    unfold redEq
    transfer [h]
    exact congrFun (congrFun h _) _
  intro J K m len
  rw [← ‡pMap_twoPow _ (len ▸ le_add_of_nonneg_left zero_le)]
  congr 1
  lin_transfer [len]
  intro h; rw [h]; simp

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
