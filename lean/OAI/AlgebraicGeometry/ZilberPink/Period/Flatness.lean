module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Coefficients
import OAI.AlgebraicGeometry.ZilberPink.Period.Curvature

/-!
# Flatness over ★ℂ
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard FormalFlags MvPolynomial

lemma Direction.entryMatrix : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {x d D}, Direction X D x d → ∀ a r c,
    D (X.entryMatrix x a r c) = ☆((aeval (shadowTip x d) (X.X.ω a r c)).snd) := by
  eventually M =>
  rintro X ⟨m,hm,s⟩ x d D h a r c
  simp only [InternalSystem.entryMatrix, of_apply]
  apply ‡Direction.der hm s h
  transfer [s]
  exact ⟨_, s.form a r c, rfl, rfl⟩

lemma balanced_connectionAt : ∀ᵂ M, ∀ {X : InternalSystem} [Finite X.index.E] [Finite X.rank.E],
    LimitedSize X → ☆(X.X.Good) → ∀ {x : X.Place}, ☆(x ∈ X.X.base) → Balanced (X.connectionAt x) := by
  eventually M =>
  intro X _ _ l h x hx
  apply balanced_withForm
  intro D E r c
  obtain ⟨d, hd⟩ := ‡exists_direction X D x
  obtain ⟨e, he⟩ := ‡exists_direction X E x
  apply add_eq_zero_iff_eq_neg.mpr
  change _ = -((X.connectionAt x D * X.connectionAt x E - X.connectionAt x E * X.connectionAt x D) r c)
  rw [Matrix.sub_apply, ‡connectionAt_product hd he, ‡connectionAt_product he hd]
  refine ‡via_sum ✧(fun a => (aeval (shadowTip x d) (X.X.ω a r c)).snd * e a -
    (aeval (shadowTip x e) (X.X.ω a r c)).snd * d a) ?_ ?_

  · intro a
    rw [‡Direction.entryMatrix l hd, ‡Direction.entryMatrix l he,
      (‡direction_iff X D x d).mp hd, (‡direction_iff X E x e).mp he]
    simp only [InternalSystem.point]
    transfer; rfl
  · have td := ‡Direction.tip l hd hx
    have te := ‡Direction.tip l he hx
    transfer [td, te, h, hx]
    exact add_eq_zero_iff_eq_neg.mp (h.curl hx td te (fun _ => rfl) (fun _ => rfl) r c)

end OAI.AlgebraicGeometry.ZilberPink.Period
