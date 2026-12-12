module

public import OAI.AlgebraicGeometry.ZilberPink.Period.LimitedTensor
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.External

/-!
# Indices of an internal instrument
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

section

variable [M : World] (X : InternalSystem)

/-- Ambient index for base coordinates. -/
abbrev InternalSystem.index : Ix := ☆X.i

/-- Vector index in root variation. -/
abbrev InternalSystem.rank : Ix := ☆X.X.n

/-- Vector index for expression. -/
abbrev InternalSystem.track (e : ★ TensorExpr) : Ix := (X.tensorSystem e).rank

/-- Base coordinate tuple. -/
abbrev InternalSystem.Place := ★(X.i → ℂ)

end

lemma finite_index : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X → Finite X.index.E := by
  eventually M =>
  intro X h
  have := ‡indexWorld
  apply Ix.finite
  have eq : X.index.card = ☆(Fintype.card X.i) := by transfer; rfl
  rw [eq]
  exact ‡LimitedSize.index h

lemma finite_rank : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X → Finite X.rank.E := by
  eventually M =>
  intro X h
  have := ‡indexWorld
  apply Ix.finite
  have eq : X.rank.card = ☆(Fintype.card X.X.n) := by transfer; rfl
  rw [eq]
  exact ‡LimitedSize.rank h

lemma finite_track : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X → ☆(X.X.Good) →
    ∀ {e : ★ TensorExpr}, Standard ☆(stock e) → Finite (X.track e).E := by
  eventually M =>
  intro X h g e he
  exact ‡finite_rank (‡limitedSize_voice h g e he)

end OAI.AlgebraicGeometry.ZilberPink.Period
