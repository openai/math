module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TateAdjunction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Comparison
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag

/-!
# Logarithms on Tate systems
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

section
variable [M : World] [Arith M] [IndexWorld M]

abbrev unitPanel (X : InternalSystem) : InternalLogPanel X Unit := ✧(LogPanel.plain (.tate _ _ 0))
abbrev tatePanel (X : InternalSystem) : InternalLogPanel X Unit := ✧(LogPanel.plain (.tate _ _ 1))
end

lemma compatiblePanel_unit : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem} (g : JumpContext S X)
    (t : Test S X) (_ : S.Pick), CompatiblePanel g t (unitPanel X) (FilteredComparison.unit _) := by
  eventually M =>
  intro _ _ _ S _ X g t p
  have r : Records (TangentFamily.unit S) (FilteredComparison.unit S.diagram) := by
    refine ⟨_,_,_,‡compatible_unit S,?_⟩
    unfold panelData
    erw [← FilteredComparison.grid_unit,← LocalComparison.unit]
    congr 2; funext; transfer; rfl
  refine ‡records_compatiblePanel p r (fun q D => ?_)
  transfer
  exact ⟨(EmbeddingReturn.shot_unit _).symm,rfl,step_W_std 0,step_F_push 0 _,Velocity.tate _ 0⟩

lemma compatiblePanel_tate : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem} (g : JumpContext S X)
    (t : Test S X) (_ : S.Pick),
    ∃ T : FilteredComparison S.diagram Unit, Records g.line T ∧ CompatiblePanel g t (tatePanel X) T := by
  eventually M =>
  intro _ _ _ S _ X g t p
  have s : CompatibleData Unit g.line (fun _ => -1) (fun _ => -2) 0 := by
    constructor
    · intros; transfer; exact ⟨rfl,rfl⟩
    · intros; simp; transfer; rfl
  refine ⟨_, ⟨_,_,_,s,rfl⟩, ‡records_compatiblePanel p ⟨_,_,_,s,rfl⟩ (fun q D => ?_)⟩
  transfer
  exact ⟨rfl,rfl,step_W_std (-1),step_F_push (-1) _,Velocity.tate _ 1⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
