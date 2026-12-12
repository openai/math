module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Target
public import OAI.AlgebraicGeometry.ZilberPink.Period.LimitedTensor
import OAI.AlgebraicGeometry.ZilberPink.Availability.StandardRange
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags

/-!
# Grade and dormant flag bridges
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open Period Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

lemma MarkGrades.exists : ∀ᵂ M, ∀ {X : InternalSystem},
    ☆X.X.Good → LimitedSize X →
    ∀ {e : ★TensorExpr}, Standard ☆(stock e) → ∃ d w, MarkGrades X e d w := by
  eventually M =>
  intro X g l e s
  have b := ‡LimitedSize.bud (‡limitedSize_voice l g e s)
  obtain ⟨d,p⟩ := ‡exists_dots (X.track e).E ✧(wt e X.X.grade) b (by
    transfer [g]; exact (g.tensorSystem e).grade)
  obtain ⟨w,q⟩ := ‡exists_dots (X.track e).E ✧(wt e X.X.weight) b (by
    transfer [g]; exact (g.tensorSystem e).weight)
  exact ⟨d,w,p,q⟩

lemma asleep_eq : ∀ᵂ M, ∀ {X : InternalSystem}, ☆X.X.Good →
    ∀ {e : ★TensorExpr} [Finite (X.track e).E] {d w}, MarkGrades X e d w → ∀ y,
    asleep X e d y = asFlt ℂ (X.track e).E ✧(((pan X.X.V e).fiber y).F) := by
  eventually M =>
  intro X g e _ d w h y
  rw [asleep, comparison, ‡(asFlt_std ℂ) _ _ _ h.grade]
  rw [‡(asGL_val ℂ), ‡(asFlt_push ℂ)]
  congr 1
  transfer [g]
  exact (g.pan_F e y).symm

lemma track_weight : ∀ᵂ M, ∀ {X : InternalSystem}, ☆X.X.Good →
    ∀ {e : ★TensorExpr} [Finite (X.track e).E] {d w}, MarkGrades X e d w → ∀ (y : Head X),
    FlagInterpolation.std (-w) =
      asFlt ℂ (X.track e).E ✧(fun p => ((pan X.X.V e).fiber y).W (-p)) := by
  eventually M =>
  intro X g e _ d w h y
  have hw : (fun i => ((-w) i : ★ℤ)) =
      asVec ℤ (X.track e).E ✧(-(wt e X.X.weight)) := by
    ext i
    rw [Pi.neg_apply, Int.cast_neg]
    change -(fun a => (w a : ★ℤ)) i = _
    rw [h.weight]
    lin_transfer
    rfl
  rw [‡(asFlt_std ℂ) _ _ _ hw]
  congr 1
  transfer [g]
  funext p
  symm
  rw [g.pan_W,neg_neg]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Availability
