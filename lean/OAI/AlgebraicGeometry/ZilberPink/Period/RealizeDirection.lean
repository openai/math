module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Direction
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Vector
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates

/-!
# Realization of a direction
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard KaehlerDifferential

lemma id_toIx [M : World] (i : Ix) :
    toIx i.E = Equiv.refl i.E := rfl

abbrev InternalSystem.point [M : World] (X : InternalSystem) (x : X.Place) : X.index.E → ★ ℂ :=
  fun a => ☆(x a)

lemma direction_iff : ∀ᵂ M, ∀ (X : InternalSystem) D x d,
    Direction X D x d ↔ ∀ a, D (X.point x a) = X.point d a := by
  eventually M =>
  intro X D x d
  unfold InternalSystem.point
  constructor
  · intro h a
    apply h; transfer; exact ⟨a,rfl,rfl⟩
  · intro h z w e
    obtain ⟨a,rfl,rfl⟩ : ∃ a, z = X.point x a ∧ w = X.point d a := by
      unfold InternalSystem.point
      transfer [e]; exact e
    exact h a

lemma point_surjective : ∀ᵂ M, ∀ (X : InternalSystem), [Finite X.index.E] →
    Function.Surjective X.point := by
  eventually M =>
  intro X _ y
  obtain ⟨z,rfl⟩ := ‡(asVec_surjective ℂ) _ y
  refine ⟨✧z, ?_⟩
  funext a
  rw [asVec_apply]
  simp only [id_toIx, Equiv.refl_apply]
  unfold InternalSystem.point
  transfer; rfl

lemma exists_direction : ∀ᵂ M, ∀ (X : InternalSystem), [Finite X.index.E] →
    ∀ D x, ∃ d, Direction X D x d := by
  eventually M =>
  intro X _ D x
  obtain ⟨d,e⟩ := ‡point_surjective X (D ∘ X.point x)
  exact ⟨d,(‡direction_iff X D x d).mpr (fun a => congrFun e.symm a)⟩

lemma plot_deriv : ∀ᵂ M, ∀ (X : InternalSystem), LimitedSize X → ☆(X.X.Good) →
    ∀ (s : ★(X.X.H.Mark)) (δ : Derivation ℚ (★ ℂ) (★ ℂ)),
    ∃ g : ★(Plot X.X.H), ☆(g.pt 0 = s) ∧
      ∀ a : ★(X.i),
        ☆(g.hit (D ℚ X.X.H.A (X.X.coord a))) = δ ☆(X.X.place s a) := by
  eventually M =>
  intro X l h s δ
  have := ‡finite_index l
  obtain ⟨d,hd⟩ := ‡exists_direction X δ ✧(X.X.place s)
  have t := ‡Direction.tip l hd (by transfer; exact ⟨_,rfl⟩)
  obtain ⟨g,h0,hh⟩ : ∃ g : ★(Plot X.X.H), ☆(g.pt 0 = s) ∧
      ☆(∀ a, g.hit (D ℚ X.X.H.A (X.X.coord a)) = d a) := by
    transfer [t,h]
    obtain ⟨u,e,-⟩ := h.tang_of_tip s t (fun _ => rfl)
    obtain ⟨g,hg,q⟩ := u.exists_plot
    exact ⟨g,hg,fun a => (q _).trans (congrFun e a)⟩
  refine ⟨g,h0,fun a => (hd _ _ ?_).symm⟩
  transfer [hh]
  exact ⟨a,rfl,hh _⟩

end OAI.AlgebraicGeometry.ZilberPink.Period
