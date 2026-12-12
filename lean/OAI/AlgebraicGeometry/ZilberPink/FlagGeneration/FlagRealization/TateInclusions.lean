module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TateObjects
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Endomorphisms
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.ComparisonMap

/-!
# Inclusions of the trivial and Tate systems
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

lemma unit_map : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem} [Finite X.rank.E]
    {g : JumpContext S X} {t : Test S X} {B : FilteredComparison S.diagram X.rank.E}
    (_ : S.Pick), Through g.x t → Begin g.x t → CompatiblePanel g t (basePanel X) B →
    ∃ f, (FilteredComparison.unit _).In B f := by
  eventually M =>
  rintro _ _ _ S _ X _ g t B p through ⟨u,m,h⟩ b
  have a := ‡compatiblePanel_unit g t p
  refine ‡link_mono (b := ✧u.β) (R := ✧u.dR) p through a.acts b.acts a.full b.full ?_ ?_ ?_
  · transfer +merge [m]
    exact ⟨⟨⟨u,rfl,rfl⟩,by simp [LogPanel.raw, LogPanel.plain]⟩, m⟩
  · intro r s
    obtain ⟨v,e⟩ : ∃ v : ★X.X.n, ☆(r = v) := by transfer; exact ⟨_,rfl⟩
    convert (h v ✧s).1 using 1
    transfer [e]; rw [e]
  · intro r s
    obtain ⟨v,e⟩ : ∃ v : ★X.X.n, ☆(r = v) := by transfer; exact ⟨_,rfl⟩
    convert (h v ✧s).2 using 1
    transfer [e]; rw [e]

lemma realizable_tate : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem} [Finite X.rank.E]
    {g : JumpContext S X} {t : Test S X} {B : FilteredComparison S.diagram X.rank.E}
    {Ω : RealizationRules S.diagram} {l d} (_ : S.Pick),
    Through g.x t → Adjoin g.x t →
    CompatiblePanel g t (endomorphismPanel X) (B.tensor B.dual) →
    Ω.PinnedRealization l d B →
    RealizableFamily Ω l (d+d) g.line := by
  eventually M =>
  rintro _ _ _ S _ X _ g t B Ω l d p through ⟨u,m,h⟩ b pinnedRealization
  obtain ⟨T,r,a⟩ := ‡compatiblePanel_tate g t p
  suffices lift : ∃ f, T.In (B.tensor B.dual) f by
    obtain ⟨_,i⟩ := lift
    exact write Unit (r.writes ((pinnedRealization.tensor pinnedRealization.dual).of_mono i a.still))
  refine ‡link_mono (b := ✧u.β) (R := ✧u.dR) p through a.acts b.acts a.full b.full ?_ ?_ ?_
  · transfer +merge [m]
    exact ⟨⟨⟨u,rfl,rfl⟩,by simp [LogPanel.dualPair, LogPanel.plain]⟩, m⟩
  · intro r s
    obtain ⟨v,e⟩ : ∃ v : ★(X.X.n × X.X.n), ☆(r = v) := by transfer; exact ⟨_,rfl⟩
    convert (h v ✧s).1 using 1
    transfer [e]; rw [e]
  · intro r s
    obtain ⟨v,e⟩ : ∃ v : ★(X.X.n × X.X.n), ☆(r = v) := by transfer; exact ⟨_,rfl⟩
    convert (h v ✧s).2 using 1
    transfer [e]; rw [e]

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
