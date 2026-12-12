module

public import OAI.AlgebraicGeometry.ZilberPink.Period.PanelAction
public import OAI.AlgebraicGeometry.ZilberPink.Period.LieAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults

/-!
# Panel of a tensor expression

Compatibility of `pan` with realizations,
pullback, connection, and soundness.

Uses/adapts conventions and inductions of *Arithmetic estimates* and Groups,
in particular `MHS.eval_action`.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
variable {n : Type} [DecidableEq n] [Fintype n]

variable (X : Panel p H n) (e f : TensorExpr)

lemma pan_x : pan X .x = X := rfl
lemma pan_one : pan X .one = Panel.powers _ _ _ 0 := rfl
lemma pan_plus : pan X (e.plus f) = (pan X e).sum (pan X f) := rfl
lemma pan_tens : pan X (e.tens f) = (pan X e).tensor (pan X f) := rfl
lemma pan_dual : pan X e.dual = (pan X e).dual := rfl

lemma pan_fiber (s) : (pan X e).fiber s = (X.fiber s).eval e := by
  induction e with
  | x => rfl
  | one => rfl
  | plus _ _ ih jh => rw [MHS.eval_plus, ← ih, ← jh]; rfl
  | tens _ _ ih jh => rw [MHS.eval_tens, ← ih, ← jh]; rfl
  | dual _ ih => rw [MHS.eval_dual, ← ih]; rfl

lemma pan_tr (s t r) : (pan X e).tr s t r = e.eval (X.tr s t r) := by
  induction e with
  | x => rfl
  | one => simp [pan_one]; rfl
  | plus _ _ ih jh => rw [TensorExpr.eval_plus, ← ih, ← jh]; rfl
  | tens _ _ ih jh => rw [TensorExpr.eval_tens, ← ih, ← jh]; rfl
  | dual _ ih => rw [TensorExpr.eval_dual, ← ih]; rfl

lemma pan_shift (s t d) : (pan X e).shift s t d = e.eval (X.shift s t d) := by
  induction e with
  | x => rfl
  | one => rfl
  | plus _ _ ih jh => rw [TensorExpr.eval_plus, ← ih, ← jh]; rfl
  | tens _ _ ih jh => rw [TensorExpr.eval_tens, ← ih, ← jh]; rfl
  | dual _ ih => rw [TensorExpr.eval_dual, ← ih]; rfl

lemma pan_P (s) : (pan X e).P s = e.eval (X.P s) := by
  induction e with
  | x => rfl
  | one => simp [pan_one]; rfl
  | plus _ _ ih jh => rw [TensorExpr.eval_plus, ← ih, ← jh]; rfl
  | tens _ _ ih jh => rw [TensorExpr.eval_tens, ← ih, ← jh]; rfl
  | dual _ ih => rw [TensorExpr.eval_dual, ← ih]; rfl

lemma pull_pan (g : Pass J H) :
    (pan X e).pull g = pan (X.pull g) e := by
  induction e with
  | x => rfl
  | one => rw [pan_one, pan_one, Panel.pull_powers]
  | plus _ _ ih jh => rw [pan_plus, pan_plus, Panel.pull_sum, ih, jh]
  | tens _ _ ih jh => rw [pan_tens, pan_tens, Panel.pull_tensor, ih, jh]
  | dual _ ih => rw [pan_dual, pan_dual, Panel.pull_dual, ih]

variable {X}

lemma sound_pan (h : X.Sound) : (pan X e).Sound := by
  let := OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalClosure.holds
  induction e with
  | x => exact h
  | one => exact Panel.Sound.powers ..
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tensor jh
  | dual _ ih => exact ih.dual

lemma pan_conn (h : X.Sound) :
    (pan X e).conn = lieAction e X.conn := by
  induction e with
  | x => rfl
  | one => rw [pan_one, lieAction_one, Panel.powers_conn]
  | plus _ _ ih jh =>
    rw [pan_plus, lieAction_plus, ← ih, ← jh]
    exact Panel.sum_conn (sound_pan _ h) (sound_pan _ h)
  | tens _ _ ih jh =>
    rw [pan_tens, lieAction_tens, ← ih, ← jh]
    exact Panel.tensor_conn (sound_pan _ h) (sound_pan _ h)
  | dual _ ih =>
    rw [pan_dual, lieAction_dual, ← ih]
    exact Panel.dual_conn (sound_pan _ h)

end OAI.AlgebraicGeometry.ZilberPink.Period
