module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TateInclusions
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Criterion
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Endomorphisms

/-!
# From geometric to formal detection
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

variable [Tangent.Current]

abbrev Lifts : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem} [Finite X.rank.E]
    [Giant S.k] (c : DiscChoices S) (p : S.Pick)
    {g : JumpContext S X} {t : Test S X} {B : FilteredComparison S.diagram X.rank.E}
    {d m}, Through g.x t → CompatiblePanel g t (basePanel X) B →
    HasPacket g.x g.j t d m →
    (gaugeExponent S c).Detection p g.low (2 * d) B m

theorem criterion_of (lift : Lifts) : Criterion RealizableData := by
  unfold Criterion
  eventually M =>
  rintro _ _ X e good lim ⟨d,h⟩
  refine ‡tate_realization (d := 2*d + 2*d) ?_
  intro S _ c g
  have := ‡indexWorld
  have := c.localComparison
  have := ‡finite_rank lim
  obtain ⟨p⟩ := c.pick
  obtain ⟨⟨_,beat⟩,t,through,b,a,test⟩ := h S g.x g.j g.stage
  obtain ⟨B,r,u,v⟩ := ‡core g p good lim through beat
  obtain ⟨_,i⟩ := ‡unit_map p through b u
  have pinnedRealization := RealizationRules.pinnedRealization i u.still (fun m => ‡lift c p through u (test m))
  exact ⟨⟨‹Finite _›,r.writes (pinnedRealization.weaken le_rfl (by omega))⟩,
    fun he => ‡realizable_tate p through (a he) v pinnedRealization⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
