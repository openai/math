module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.At
public import Mathlib.RingTheory.Algebraic.Defs
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Algebraic constants in NC

Use the algorithm for regular analytic roots on the minimal polynomial.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Polynomial

variable {K : Type} [RCLike K] [Coord K] [NCRCLike K]

theorem NCConst.of_isAlgebraic_over {F : Type*} [Field F] [CharZero F] [Algebra F K]
    {x : K} (hx : IsAlgebraic F x) (h : ∀ c, NCConst (algebraMap F K c)) : NCConst x := by
  let p := minpoly F x
  have hn : NCAt (fun z => aeval z p) x := by
    simp only [aeval_eq_sum_range, Algebra.smul_def]
    exact .sum fun _ _ => (NCAt.const (h _)).mul (NCAt.id.pow _)
  have hr : aeval x p = 0 := minpoly.aeval F x
  have hs : p.Separable := (minpoly.irreducible hx.isIntegral).separable
  apply hn.const_of_zero hr
  rw [((p.hasDerivAt_aeval x).hasFDerivAt.restrictScalars ℝ).fderiv]
  exact fun _ _ h' => mul_right_cancel₀ (hs.aeval_derivative_ne_zero hr) h'

theorem NCConst.of_isAlgebraic {x : K} (hx : IsAlgebraic ℚ x) : NCConst x :=
  of_isAlgebraic_over hx fun c _ _ => RunsR.ratCast c

end OAI.MathematicalPhysics.NewtonianGravity.NC
