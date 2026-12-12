module

public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion

/-!
# Integer Jacobian inequality

The chart at each place is chosen independently. The estimate allows moving chart
coefficients and requires explicit degree and height bounds on the equations
that the integer tuple must avoid.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Jacobian (clearedJacobian)

/-- Choose finitely many rational coordinate systems ("charts") on affine
space, with Jacobians J. Given an integer tuple x along with integer values
of every chart there, all of height ≤ H. From the volume in x-coordinates
compute change of volume:

* at each prime, to the chosen chart (Jacobian J);
* at infinity, to log-coordinates in the chosen chart (Jacobian J divided
  by the product of the coordinates).

The sum of log sizes of these scalings is at most H/n. By the product
formula we can clear denominators by a common factor, as in `clearedJacobian`.

Assume dimensions and degrees bounded by n. Assume x avoids small-height
relations (up to degree T(n) and log coefficient height H/c), where T
denotes a fixed iterate of exp. The threshold on H and ratio of H to chart
coefficient log height may depend on c as well as n, again via an absolute
tower T. Thus the result applies when the chart coefficients have height o(H)
and x is algebraically independent over small elements in a search model.
-/
@[expose] public def IntegerJacobianEstimate (t : ℕ) : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Nonempty A]
    (n c H : ℝ), 10 ≤ n → 1 ≤ c → exp^[t] (n+c) ≤ H →
    Fintype.card I ≤ n → Fintype.card A ≤ n →
  ∀ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z.totalDegree ≤ n → (∀ a i, (N a i).totalDegree ≤ n) →
    (∀ m, |((Z.coeff m : ℤ) : ℝ)| ≤ exp (H / exp^[t] (n+c))) →
    (∀ a i m, |(((N a i).coeff m : ℤ) : ℝ)| ≤ exp (H / exp^[t] (n+c))) →
  ∀ (x : I → ℤ) (y : A → I → ℤ),
    (∀ i, |(x i : ℝ)| ≤ exp H) →
    (∀ a i, |(y a i : ℝ)| ≤ exp H) →
    (∀ a i, y a i ≠ 0) →
    eval x Z ≠ 0 →
    (∀ a, eval x (clearedJacobian Z (N a)) ≠ 0) →
    (∀ a i, eval x (N a i) = eval x Z * y a i) →
    (∀ p : MvPolynomial I ℤ, p ≠ 0 → p.totalDegree ≤ exp^[t] n →
      (∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp (H/c)) → eval x p ≠ 0) →
  ∀ chart : Place ℚ → A,
    Gauge.mean (fun v : Place ℚ =>
      log (v.abv (eval x (clearedJacobian Z (N (chart v))))) -
      Gauge.arch v (∑ i, log |(y (chart v) i : ℝ)|)) ≤ H/n

/-- An absolute tower height for the integer Jacobian estimate. No effort is
made to optimize it. -/
@[expose] public def IntegerJacobianBound : Prop := IntegerJacobianEstimate 100

end OAI.NumberTheory.EffectiveVojta.Jacobian
