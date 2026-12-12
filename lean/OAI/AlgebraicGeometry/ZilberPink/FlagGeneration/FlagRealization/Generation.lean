module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TensorData
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.UniformBounds
public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationCriterion
import OAI.AlgebraicGeometry.ZilberPink.Period.FieldVelocity
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.LatticeGerms

/-!
# Generation from realization of the initial system
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

lemma tempo_unique : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ℂ} {X : InternalSystem} {D} {x d v : X.Place},
    DirectionData f X D x d → DirectionData f X D x v → d = v := by
  eventually M =>
  intro _ _ _ f X D x d v h g
  have e (a : ★X.i) : ☆(d a) = ☆(v a) := by
    obtain ⟨y,hy,ey⟩ := h a
    obtain ⟨z,hz,ez⟩ := g a
    rw [ey,ez,f.injective (hy.symm.trans hz)]
  transfer [e]; exact funext e

variable [Tangent.Current]

private lemma play [M : World] [Arith M] [AutWorld M] [TwoAdic M]
    {S : Scale} [Giant S.k] {c : DiscChoices S} {X : InternalSystem} (g : JumpContext S X)
    (e : ★TensorExpr) [Finite (X.track e).E] (d : ℕ)
    {b w A} (read : TensorConnection S.K.subtype X e (tplace X g.x) A)
    (h : (gaugeExponent S c).PinnedRealization g.low d (FilteredComparison.grid (target X e S.twist g.j) b w A)) :
    Run S X g.x g.j e d b w := by
  constructor
  · obtain ⟨D,r,cost,low⟩ := h.see
    refine ⟨D,?_,cost,low⟩
    have eq : (FilteredComparison.grid (target X e S.twist g.j) b w A).L = FlagInterpolation.std b :=
      funext fun _ => FlagInterpolation.vecSpan_std ..
    rw [←eq]; exact r
  · intro F high
    exact h.cr g.stage.trdeg high.good (high.griff A read)

private lemma perform : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M]
    {S : Scale} [Giant S.k] (c : DiscChoices S) {X : InternalSystem} (g : JumpContext S X)
    (e : ★TensorExpr) [Finite (X.track e).E] (d : ℕ)
    {b w}, RealizableFamily (gaugeExponent S c) g.low d (g.tensorFamily e) → MarkGrades X e b w →
    Run S X g.x g.j e d b w := by
  eventually M =>
  rintro _ _ S _ c X g e _ d b w ⟨_,q,t,A,s,h⟩ m
  obtain ⟨p⟩ := c.pick
  have bq : b = q := by
    funext r
    apply Int.cast_injective (α := ★ℤ)
    rw [(s.label p r).1, congrFun m.grade r]
    lin_transfer
    rfl
  have wt : w = t := by
    funext r
    apply Int.cast_injective (α := ★ℤ)
    rw [(s.label p r).2, congrFun m.weight r]
    lin_transfer
    rfl
  subst q t
  have dot : TensorConnection S.K.subtype X e (tplace X g.x) A := by
    intro D z t
    obtain rfl := ‡tempo_unique t (g.tempo D)
    ext r t : 1
    rw [Matrix.map_apply, Subfield.coe_subtype,s.conn p]
    lin_transfer
    rfl
  have z : target X e S.twist g.j = ComparisonFamily.fromPointComparison S.twist _ (g.tensorFamily e).shot := by
    unfold target
    congr 1; funext; transfer; rfl
  refine play (c := c) g e d dot ?_
  rw [z]; exact h

theorem builds (back : ArcCertification) : Builds RealizableData := by
  unfold Builds
  eventually M =>
  intro _ _ X _ l r
  obtain ⟨d,h⟩ := r
  refine ⟨d,?_⟩
  intro S x j s e _ n q w st pr m
  have c := ‡back S s.good
  have : Giant S.k := ⟨s.good.k⟩
  have := ‡indexWorld
  have := c.localComparison
  have := ‡finite_index l
  choose v hv using ‡exists_tempo s.place
  let g : JumpContext S X := ⟨x,j,v,s,hv⟩
  exact ‡perform c g e (d*n) (‡realizable_tensorFamily g (h S c g) e n st pr) m

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
