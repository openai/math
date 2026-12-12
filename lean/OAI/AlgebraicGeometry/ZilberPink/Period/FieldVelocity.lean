module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Coefficients

/-!
# Field of definition and directional velocities
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard FormalFlags

lemma PlaceIn.range : ∀ᵂ M, ∀ {K : Type} [Field K]
    {f : K →+* ★ ℂ} {X : InternalSystem} {x}, PlaceIn f X x →
      ∀ z : ★ ℂ, ☆(∃ a, z = x a) → z ∈ Set.range f := by
  eventually M =>
  intro K _ f X x h z hz
  obtain ⟨a,rfl⟩ : ∃ a : ★(X.i), z = ☆(x a) := by transfer [hz]; exact hz
  exact h a

lemma FormIn.range : ∀ᵂ M, ∀ {K : Type} [Field K]
    {f : K →+* ★ ℂ} {X : InternalSystem}, FormIn f X →
      ∀ z : ★ ℂ, ☆(∃ a r c d, z = (X.X.ω a r c).coeff d) → z ∈ Set.range f := by
  eventually M =>
  intro K _ f X h z hz
  obtain ⟨a,r,c,d,rfl⟩ : ∃ (a : ★(X.i)) (r c : ★(X.X.n)) (d : ★(X.i →₀ ℕ)),
      z = ☆(let p := X.X.ω a r c; p.coeff d) := by transfer [hz]; exact hz
  exact h a r c d

lemma DirectionData.read : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ ℂ} {X : InternalSystem} {x d D}, DirectionData f X D x d →
      ∀ z w : ★ ℂ, ☆(∃ a, z = x a ∧ w = d a) → ∃ y, z = f y ∧ w = f (D y) := by
  eventually M =>
  intro K _ _ f X x d D h z w hz
  obtain ⟨a,rfl,rfl⟩ : ∃ a : ★(X.i), z = ☆(x a) ∧ w = ☆(d a) := by
    transfer [hz]; exact hz
  exact h a

lemma tempo_direction : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ ℂ} {X : InternalSystem} {x}, PlaceIn f X x →
      ∀ {D : Derivation ℚ K K} {E : Derivation ℚ (★ ℂ) (★ ℂ)}, (∀ y, E (f y) = f (D y)) →
        ∀ d, DirectionData f X D x d ↔ Direction X E x d := by
  eventually M =>
  intro K _ _ f X x hx D E e d
  constructor
  · intro h z w hz
    obtain ⟨y,rfl,rfl⟩ := ‡DirectionData.read h z w hz
    exact e y
  · intro h a
    obtain ⟨y,hy⟩ := hx a
    exact ⟨y,hy.symm,(h ☆(x a) ☆(d a) (by transfer; exact ⟨a,rfl,rfl⟩)).symm.trans (hy ▸ e y)⟩

lemma exists_tempo : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ ℂ} {X : InternalSystem} [Finite X.index.E] {x}, PlaceIn f X x →
      ∀ D, ∃ d, DirectionData f X D x d := by
  eventually M =>
  intro K _ _ f X _ x hx D
  obtain ⟨E,e⟩ := extend_der f D
  obtain ⟨d,h⟩ := ‡exists_direction X E x
  exact ⟨d,(‡tempo_direction hx e d).mpr h⟩

end OAI.AlgebraicGeometry.ZilberPink.Period
