module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.FilteredComparison
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.TensorClosure
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Auxiliary
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Generation
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-!
# Closure properties of pinned realizations
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

namespace RealizationRules

variable {R : Diagram} [CharZero R.K]
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {S : RealizationRules R} {low : Set R.Pick} {d e : ℕ}
variable {X : FilteredComparison R I} {Y : FilteredComparison R J}

lemma PinnedRealization.cr (g : S.PinnedRealization low d X) (tr : Algebra.trdeg ℚ R.K < Cardinal.aleph0)
    {F} (good : ModuleFlag.Good F) (griff : ∀ D, F.Griff (covK X.conn D)) :
    S.CR X.snap F :=
  S.arena.generates g.rich tr g.toOn.scene g.pinned F good griff

lemma PinnedRealization.weaken (g : S.PinnedRealization low d X) {low' d'} (l : low' ⊆ low) (h : d ≤ d') :
    S.PinnedRealization low' d' X :=
  ⟨g.toOn, g.rich, S.see_weaken g.see l h, g.pinned⟩

lemma pinnedRealization_unit (rich : S.Rich) : S.PinnedRealization low d (FilteredComparison.unit R) := by
  have h : S.On (FilteredComparison.unit R) := ⟨ComparisonFamily.still_unit _, S.arena.one.playable⟩
  refine ⟨h, rich, ?_, S.arena.pinned_one⟩
  unfold FilteredComparison.L FilteredComparison.unit
  simp only [scale_jump]
  exact S.see_weaken (S.see_unit low) le_rfl (Nat.zero_le _)

lemma PinnedRealization.sum (g : S.PinnedRealization low d X) (f : S.PinnedRealization low d Y) :
    S.PinnedRealization low d (X.sum Y) := by
  have h : S.On (X.sum Y) :=
    ⟨g.still.sum f.still, (g.toOn.scene.plus f.toOn.scene).playable⟩
  refine ⟨h, g.rich, ?_, g.pinned.plus f.pinned⟩
  unfold FilteredComparison.L FilteredComparison.sum
  simp only [ModuleFlag.scale_plus]
  exact S.see_sum g.see f.see

lemma PinnedRealization.tensor (g : S.PinnedRealization low d X) (f : S.PinnedRealization low e Y) :
    S.PinnedRealization low (d+e) (X.tensor Y) := by
  have h : S.On (X.tensor Y) :=
    ⟨g.still.tensor f.still, (g.toOn.scene.tensor f.toOn.scene).playable⟩
  refine ⟨h, g.rich, ?_, g.pinned.tensor f.pinned⟩
  unfold FilteredComparison.L FilteredComparison.tensor
  simp only [scale_tensor]
  exact S.see_tensor g.see f.see

lemma PinnedRealization.dual (g : S.PinnedRealization low d X) : S.PinnedRealization low d X.dual := by
  have h : S.On X.dual := ⟨g.still.dual, g.toOn.scene.dual.playable⟩
  refine ⟨h, g.rich, ?_, g.pinned.dual⟩
  unfold FilteredComparison.L FilteredComparison.dual
  simp only [scale_dual]
  exact S.see_dual g.see

lemma PinnedRealization.of_mono (g : S.PinnedRealization low d Y) {f} (i : X.In Y f) (hX : X.snap.Still) :
    S.PinnedRealization low d X := by
  have h : S.On X := by
    obtain ⟨F, hF, gr⟩ := g.playable
    exact ⟨hX, _, S.lr_comap i.goodMap i.mono hF,
      fun D => (gr D).comap (i.horizontal.covL_mulVec D)⟩
  refine ⟨h, g.rich, ?_, g.pinned.of_mono ⟨i.goodMap, i.horizontal⟩ i.mono⟩
  rw [FilteredComparison.L, ← i.F, ModuleFlag.scale_comap, ← funext i.W]
  exact S.see_comap i.goodMap i.mono g.see

lemma PinnedRealization.of_epi (g : S.PinnedRealization low d X) {f} (i : X.Out Y f) (hY : Y.snap.Still) :
    S.PinnedRealization low d Y := by
  have h : S.On Y := by
    obtain ⟨F, hF, gr⟩ := g.playable
    exact ⟨hY, _, S.lr_map i.goodMap i.epi hF,
      fun D => (gr D).map (i.horizontal.covL_mulVec D)⟩
  refine ⟨h, g.rich, ?_, g.pinned.of_epi ⟨i.goodMap, i.horizontal⟩ i.epi⟩
  rw [FilteredComparison.L, ← i.F, ModuleFlag.scale_map, ← funext i.W]
  exact S.see_map i.goodMap i.epi g.see

end RealizationRules
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
