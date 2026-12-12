module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Connections

/-!
# Realization bounds under tensor operations
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

lemma realizable_sum : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {Ω : RealizationRules S.diagram}
    {l : Set S.Pick} {d : ℕ} [IndexWorld M] [LocalComparison S.twist]
    {i j : Ix} {X : TangentFamily S i} {Y : TangentFamily S j},
    RealizableFamily Ω l d X → RealizableFamily Ω l d Y → RealizableFamily Ω l d (X.sum Y) := by
  eventually M =>
  rintro _ _ S _ _ _ _ _ i j X Y ⟨_,_,_,_,sx,x⟩ ⟨_,_,_,_,sy,y⟩
  apply write (i.E ⊕ j.E)
  refine ⟨_,_,_,‡compatible_sum _ _ sx sy,?_⟩
  have h := LocalComparison.sum (σ := S.twist) i.E j.E X.shot Y.shot
  have e : ComparisonFamily.fromPointComparison S.twist (i.E ⊕ j.E) (X.sum Y).shot = _ :=
    Eq.trans (by congr 1; funext; transfer +merge; rfl) h
  erw [e,FilteredComparison.grid_sum]
  exact x.sum y

lemma realizable_unit : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {Ω : RealizationRules S.diagram}
    {l : Set S.Pick} {d : ℕ} [IndexWorld M] [LocalComparison S.twist],
    Ω.Rich → RealizableFamily Ω l d (TangentFamily.unit S) := by
  eventually M =>
  intro _ _ S _ _ _ _ _ r
  apply write Unit
  refine ⟨_,_,_,‡compatible_unit S,?_⟩
  have e : ComparisonFamily.fromPointComparison S.twist Unit (TangentFamily.unit S).shot = ComparisonFamily.unit _ := by
    rw [← LocalComparison.unit]
    congr 1; funext; transfer; rfl
  erw [e,FilteredComparison.grid_unit]
  exact RealizationRules.pinnedRealization_unit r

lemma realizable_tensor : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {Ω : RealizationRules S.diagram}
    {l : Set S.Pick} {d : ℕ} [IndexWorld M] [LocalComparison S.twist]
    {d' : ℕ} {i j : Ix} {X : TangentFamily S i} {Y : TangentFamily S j},
    RealizableFamily Ω l d X → RealizableFamily Ω l d' Y → RealizableFamily Ω l (d+d') (X.tensor Y) := by
  eventually M =>
  rintro _ _ S _ _ _ _ _ _ i j X Y ⟨_,_,_,_,sx,x⟩ ⟨_,_,_,_,sy,y⟩
  apply write (i.E × j.E)
  refine ⟨_,_,_,‡compatible_tensor _ _ sx sy,?_⟩
  have h := LocalComparison.tensor (σ := S.twist) i.E j.E X.shot Y.shot
  have e : ComparisonFamily.fromPointComparison S.twist (i.E × j.E) (X.tensor Y).shot = _ :=
    Eq.trans (by congr 1; funext; transfer +merge; rfl) h
  erw [e,FilteredComparison.grid_tensor]
  exact x.tensor y

lemma realizable_dual : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {Ω : RealizationRules S.diagram}
    {l : Set S.Pick} {d : ℕ} [IndexWorld M] [LocalComparison S.twist]
    {i : Ix} {X : TangentFamily S i}, RealizableFamily Ω l d X → RealizableFamily Ω l d X.dual := by
  eventually M =>
  rintro _ _ S _ _ _ _ _ i X ⟨fin,_,_,_,sx,x⟩
  refine ⟨fin,_,_,_,‡compatible_dual _ sx,?_⟩
  have h := LocalComparison.dual (σ := S.twist) i.E X.shot
  have e : ComparisonFamily.fromPointComparison S.twist i.E X.dual.shot = _ :=
    Eq.trans (by congr 1; funext; transfer +merge; rfl) h
  erw [e,FilteredComparison.grid_dual]
  exact x.dual

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
