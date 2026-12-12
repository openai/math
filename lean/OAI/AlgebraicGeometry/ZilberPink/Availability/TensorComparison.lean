module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.RealizationBounds
import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.FlagOperations

/-! Tensor glints. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Availability PeriodBounds MarkedSystems FormalFlags FlagInterpolation

open Function
open scoped LaurentSeries

variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]
variable {i j : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
variable {S : Scale}
variable {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j}
variable {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
variable {F : ModuleFlag S.K⸨X⸩ i} {F' : ModuleFlag S.K⸨X⸩ j}

variable (v : S.Visitor) (l : S.Pool v.p) (h : InSmallDisc S.Soft v.phase.s)

lemma glint_unit : S.focusHead (ComparisonFamily.unit _) (ModuleFlag.jump 0) v l h = ModuleFlag.jump 0 := by
  rw [focusHead,l.view_ne _ _ v.phase.nonzero,Loop.Probe.view_jump]
  change push 1 (push 1 _) = _
  rw [push_one,push_one]

lemma HorizontalData.glint_dual (a : S.HorizontalData X F D) :
    S.focusHead X.dual (FlagGeneration.dualF F) v l h = FlagGeneration.dualF (S.focusHead X F v l h) := by
  simp only [focusHead,ComparisonFamily.dual,l.view_ne _ _ v.phase.nonzero,
    Loop.Probe.view_dual _ (a.reel v.p l)]
  rw [push_dual,push_dual]

lemma HorizontalData.glint_tensor (a : S.HorizontalData X F D) (b : S.HorizontalData Y F' E) :
    S.focusHead (X.tensor Y) (F.tensor F') v l h =
      (S.focusHead X F v l h).tensor (S.focusHead Y F' v l h) := by
  simp only [focusHead,ComparisonFamily.tensor,l.view_ne _ _ v.phase.nonzero,
    Loop.Probe.view_tensor _ (a.reel v.p l) (b.reel v.p l)]
  rw [push_tens,push_tens]

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
