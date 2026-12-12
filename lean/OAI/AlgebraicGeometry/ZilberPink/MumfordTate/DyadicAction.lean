module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ReturnContext
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSystem

/-! # Dyadic action -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open SchwarzBounds HodgeBounds

variable {i : FI} {X : AffineSystem i} {Z : Hall}

local notation "up" => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])

lemma gamma_up (h : X.Good) (f : Pass Z X.H) (a) :
    up (gamma X f a) = (X.V.pull f).toArithmeticSystem.onAnchor a := by
  rw [gamma, dite_eq_left (show (X.V.pull f).toArithmeticSystem.Integral from (h.four.pull f).integral),
      ArithmeticSystem.Integral.up_onAnchorZ]

lemma gammaOn_up (h : X.Good) (f : Pass Z X.H) (e : TensorExpr) (a) :
    up (gammaOn X f e a) = ((pan X.V e).pull f).toArithmeticSystem.onAnchor a := by
  rw [gammaOn, MonoidHom.comp_apply, TensorExpr.map_eval, gamma_up h]
  change e.eval (X.V.tr _ _ _) = (pan X.V e).tr _ _ _
  rw [pan_tr]

lemma gammaOn_Z (h : X.Good) (f : Pass Z X.H) (e : TensorExpr) :
    gammaOn X f e = ((four_pan h.four e).pull f).integral.onAnchorZ := by
  apply MonoidHom.ext
  intro a
  apply ArithmeticSystem.Integral.up_injective
  rw [gammaOn_up h, ArithmeticSystem.Integral.up_onAnchorZ]
  rfl

lemma gammaOn_continuous (h : X.Good) (f : Pass Z X.H) (e : TensorExpr) :
    Continuous (gammaOn X f e) := by
  rw [gammaOn_Z h]
  exact ArithmeticSystem.Integral.continuous_onAnchorZ _

lemma gammaOn_four (h : X.Good) (f : Pass Z X.H) (e : TensorExpr) (a) :
    ‖(up (gammaOn X f e a)).val - 1‖ ≤ 1/4 := by
  rw [gammaOn_up h]
  exact (four_pan h.four e).pull f _ _ _

lemma gammaOn_moor (h : X.Good) (f : Pass Z X.H) (e : TensorExpr) (s t r) :
    up (gammaOn X f e (Z.moor s t r)) =
      (pan X.V e).tr (f.lift s) (f.lift t) (f.sendLift _ _ r) := by
  rw [gammaOn_up h, ArithmeticSystem.onAnchor_moor]
  rfl

lemma gammaOn_jump (h : X.Good) (f : Pass Z X.H) (e : TensorExpr)
    {J : Type} (b : MarkedOrbitBranch Z J) {j} (p : Pick b.leaf j) :
    up (gammaOn X f e (b.jump p)) =
      (pan X.V e).toArithmeticSystem.onAnchor ((b.pass f).jump p) := by
  -- cf PeriodBounds.ArithmeticOrbits.Dyadic.Comparison
  rw [MarkedOrbitBranch.jump, gammaOn_moor h, MarkedOrbitBranch.jump, ArithmeticSystem.onAnchor_moor, Pass.sendLift]
  erw [f.send_via]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
