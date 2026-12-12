module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Exponentiation
import OAI.NumberTheory.Transcendence.Shared.Matrix.Exp
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHMatrix

/-!
# A transient impulse

Incoming along the exponential.
see also cexp API
(val_cexp, val_inv_cexp, cexp_zero)
private in OAI.NumberTheory.Transcendence.Exponential.Flow.Grade.Complex;
same facts/calculations used here and/or in PulseLie.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups Matrix

open NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (g : GL n ℂ)

abbrev impulseDirection (t : ℂ) := cexp (t • A) * g

lemma spurt_zero : impulseDirection A g 0 = g :=
  Units.ext (by rw [impulseDirection, Units.val_mul, cexp_val, zero_smul, exp_zero, one_mul])

lemma spurt_eval (e : TensorExpr) (t) :
    e.eval (impulseDirection A g t) = impulseDirection (lieAction e A) (e.eval g) t := by
  rw [impulseDirection,map_mul,eval_cexp,lieAction_smul]

lemma spurt_deriv :
    HasDerivAt (fun t => (impulseDirection A g t).val) (A * g.val) 0 :=
  (MExp.deriv_zero ℂ A).mul_const _

open OAI.NumberTheory.Transcendence.MumfordTate.M.RH

lemma spurt_inv_deriv :
    HasDerivAt (fun t => (impulseDirection A g t)⁻¹.val) (g⁻¹.val * -A) 0 := by
  have h := deriv_GL_inv_of_ode (a := 0) (M := -A) (impulseDirection A g) (by
    rw [spurt_zero, Matrix.neg_mul, neg_neg]
    exact spurt_deriv ..)
  rwa [spurt_zero] at h

lemma spurt_deriv_entry (i j) :
    HasDerivAt (fun t => (impulseDirection A g t).val i j) ((A * g.val) i j) 0 :=
  matrix_hasDerivAt.mp (spurt_deriv A g) i j

lemma spurt_inv_deriv_entry (i j) :
    HasDerivAt (fun t => (impulseDirection A g t)⁻¹.val i j) ((g⁻¹.val * -A) i j) 0 :=
  matrix_hasDerivAt.mp (spurt_inv_deriv A g) i j

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
