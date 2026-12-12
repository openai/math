module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitBounds
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ExactLocus
public import OAI.AlgebraicGeometry.ZilberPink.Period.InternalIndices

/-! # Output along any availability-qualified system -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open Nonstandard

variable [W : World] [Nonstandard.Arith W]

structure HodgeEstimates (X : InternalSystem) : Prop where
  orbitBounds {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C u : ★ℝ} {e : ★TensorExpr} :
    Huge u → Standard ☆(stock e) → Subpower u C →
    ☆(Complex.I ∈ Z.E) → ☆(ReturnContext X.X f m C) →
    ∃ H, Subpower u H ∧ ☆(OrbitBounds X.X f m e H)
  comparison {s : ★(X.X.H.Mark)} {u : ★ℝ} {e : ★TensorExpr}
      {v : ★(e.idx X.X.n → ℤ)} :
    Huge u → Standard ☆(stock e) →
    ☆(X.X.Here s) → ReturnEstimates.Pays (i := X.index) (.poly u) ☆(X.X.place s) →
    Poly u ☆(‖v‖) → ☆(FixesTensor (X.X.V.fiber s).mt e v) →
    ReturnEstimates.Pays (i := X.track e) (.poly u)
      ☆((e.eval (X.X.V.P s))⁻¹.val *ᵥ (Int.cast ∘ v))
  gap {s : ★(X.X.H.Mark)} {e : ★TensorExpr}
      {v : ★(e.idx X.X.n → ℤ)} {y : ★(e.idx X.X.n → ℂ)} :
    Standard ☆(stock e) →
    ☆(X.X.Here s) → ReturnEstimates.Pays (i := X.index) .small ☆(X.X.place s) →
    Limited ☆(‖v‖) →
    ☆(Int.cast ∘ v ∈ ((pan X.X.V e).fiber s).W 0) →
    ☆(y ∈ ((pan X.X.V e).fiber s).F 0) →
    Tiny ☆(dist (Int.cast ∘ v) y) →
    ☆(FixesTensor (X.X.V.fiber s).mt e v)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
