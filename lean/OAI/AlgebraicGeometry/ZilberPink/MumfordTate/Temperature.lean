module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ComparisonCost
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ReturnContrast

/-!
# Light point
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open RealAPI

lemma deepLow : ∀ᵂ M, ∀ {X : InternalSystem}, ☆(X.X.Good) → LimitedSize X →
    ∀ {e : ★TensorExpr} [Finite (X.track e).E], Standard ☆(stock e) →
    ∀ {s : Head X}, ☆(X.X.Here s) →
    ∀ {k}, Huge k → Subpower k ☆(Real.log (2 + ‖X.X.place s‖)) →
    ∀ {z}, sExp (-(sSqrt k)) ≤ cnorm z → cnorm z ≤ sExp (sSqrt k) →
    SmallReturns k (comparison X e s) z := by
  eventually M =>
  intro X g size e _ std s here k hk low z lo hi
  have pos := (exp_pos _).trans_le lo
  refine ⟨?_,?_⟩
  · transfer [pos];exact norm_pos_iff.mp pos
  intro β lb hb
  have b0 : 0 < st β := by linarith
  have u := (hk.rpow_of_st b0).exp
  have : Giant (swell k β) := ⟨u⟩
  have price : Poly (swell k β) (sExp (sSqrt k)) := by
    apply Poly.self.of_le
    apply exp_le_exp.mpr
    rw [sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le hk.one_le
    by_contra! h
    have t := lb.st_mono (show Limited ((1:★ℝ)/2) from ?_) h.le
    · simp at t; linarith
    simpa using (Limited.ratCast (M:=M) (1/2))
  refine ⟨‡comparison_bound g size std here ?_, price.of_le hi, price.of_le ?_⟩
  · refine Poly.self.of_le ?_
    have c := low.cost.lt_rpow hk lb b0
    unfold swell
    transfer [c]; exact (Real.log_le_iff_le_exp (by positivity)).mp c.le
  · change cnorm _ ≤ _
    transfer [lo]
    rw [Real.exp_neg] at lo
    have : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) lo
    rw [norm_inv,norm_mul, Nat.cast_ofNat, Complex.norm_ofNat, inv_le_comm₀ (by positivity) (by positivity)]
    linarith

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
