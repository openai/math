module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Target
public import OAI.AlgebraicGeometry.ZilberPink.Availability.CostClasses
public import OAI.AlgebraicGeometry.ZilberPink.Period.LimitedSize
public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixCost
public import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSystem

/-!
# Comparison cost
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

lemma comparison_bound : ∀ᵂ M, ∀ {X : InternalSystem}, ☆(X.X.Good) → LimitedSize X →
    ∀ {e : ★TensorExpr} [Finite (X.track e).E], Standard ☆(stock e) →
    ∀ {s : Head X}, ☆(X.X.Here s) →
    ∀ {p} [Alcove p], p ☆(2 + ‖X.X.place s‖) → Both p (comparison X e s) := by
  eventually M =>
  intro X g size e _ std s here p _ h
  let x := ☆(2 + ‖X.X.place s‖)
  have t : Holds p x := Holds.of_le h (by
    change |x| ≤ x
    transfer +zeta; exact (abs_of_nonneg (by positivity)).le)
  have ce : Standard ☆(cost e) := std.of_le (by transfer;exact cost_le_stock _)
  obtain ⟨n,hn⟩ := ce.mul (‡LimitedSize.bud size)
  apply ‡(asGL_bound ℂ) readsComplex (p:=p) (t.pow n)
  change _ ≤ |x ^ n|
  transfer +zeta [g,here,hn]
  obtain ⟨j,m,r⟩ := here
  simp only [Nat.cast_id] at hn
  subst_vars
  have u := g.pan_growth e j _ m
  rw [r] at u
  exact u.trans (le_abs_self _)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
