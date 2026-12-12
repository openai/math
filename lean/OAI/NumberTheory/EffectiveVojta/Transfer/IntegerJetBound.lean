module

public import OAI.NumberTheory.EffectiveVojta.Transfer.PolynomialRelations
public import OAI.NumberTheory.EffectiveVojta.Transfer.StandardNumberField
public import OAI.NumberTheory.EffectiveVojta.Jacobian.IntegerEstimate
public import OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
import all OAI.NumberTheory.Vojta.Geometry.Boundary.IntegralBound

-- Menu.local_identity

/-!
# A jet version of the effective integer Jacobian bound

We replace the integer polynomial parameters by their 1-jets and name
the avoidance condition using `Pair`. This is the estimate we will transfer.
It still deals with ordinary integer coordinates.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open Real MvPolynomial OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Jacobian (clearedJacobian)
open OAI.NumberTheory.Vojta.Geometry.Boundary

def block (d : ℕ) (A : ℕ → ℕ → ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => A i j

def det (d : ℕ) (A : ℕ → ℕ → ℚ) : ℚ := (block d A).det

def cost (d : ℕ) (y : ℕ → ℚ) (v : Place ℚ) : ℝ :=
  full v (fun i : Fin d => y i)

/-- Integer Jacobian estimate with jet data.

Base integer point `x`, directions `ξ`; chart integer coordinates `y`,
chart logarithmic directional derivatives `η`. `z`,`t` are the jet of a
common-denominator polynomial. The numerator polynomials must give the
jets predicted by the product rule. Provided the range and avoidance conditions,
the mean net gain (log absolute Jacobian determinant, minus untruncated charge)
on choosing one chart per place is at most `H/n`. -/
def Estimate (T : ℝ → ℝ) : Prop :=
  ∀ (d s : ℕ) (n c H : ℝ) (D : ℕ),
    0 < d → 0 < s → d ≤ n → s ≤ n →
    10 ≤ n → 1 ≤ c → 0 ≤ H → T (n + c) ≤ H → T n ≤ D →
  ∀ (x : ℕ → ℚ),
    (∀ y b, Pair d x y (H / c) (D + (D + 1) ^ d) 0 b → b = 0) →
    (∀ i < d, Whole (x i) ∧ height (x i) ≤ H) →
  ∀ (ξ : ℕ → ℕ → ℚ) (z : ℚ) (t : ℕ → ℚ),
    det d ξ ≠ 0 → z ≠ 0 →
    Jet d x ξ n (H / T (n + c)) z t →
  ∀ (y : ℕ → ℕ → ℚ) (η : ℕ → ℕ → ℕ → ℚ),
    (∀ a < s, det d (η a) ≠ 0) →
    (∀ a < s, ∀ i < d, Whole (y a i) ∧ y a i ≠ 0 ∧ height (y a i) ≤ H) →
    (∀ a < s, ∀ i < d, ∃ t',
      Jet d x ξ n (H / T (n + c)) (z * y a i) t' ∧
      ∀ j < d, t' j = z * (y a i * η a j i) + y a i * t j) →
  ∀ (f : RealWorld.Cost ℚ),
    (∀ v, ∃ a, a < s ∧ f v = RealWorld.logAbs (det d (η a)) v - cost d (y a) v) →
    RealWorld.mean f ≤ H / n

section

variable {d : ℕ} {x y : ℕ → ℚ} {ξ η : ℕ → ℕ → ℚ} {z : ℚ}
  {Z : MvPolynomial (Fin d) ℤ} {N : Fin d → MvPolynomial (Fin d) ℤ}

private lemma ev_clearedJac (hξ : det d ξ ≠ 0) (hZ : ev x Z = z)
    (hN : ∀ i : Fin d, ev x (N i) = z * y i)
    (hd : ∀ (i j : Fin d), diff x (ξ j) (N i) =
      z * (y i * η j i) + y i * diff x (ξ j) Z) :
    ev x (clearedJacobian Z N) = ((z ^ 2) ^ d / det d ξ) * det d η * ∏ i : Fin d, y i := by
  let J := (ev x).mapMatrix (Matrix.of fun i k =>
    Z * pderiv k (N i) - N i * pderiv k Z)
  let B := Matrix.of fun j i : Fin d => y i * block d η j i
  have he : block d ξ * J.transpose = (z ^ 2) • B := by
    ext j i
    rw [Matrix.mul_apply]
    change (∑ k : Fin d, ξ j k * ev x (Z * pderiv k (N i) - N i * pderiv k Z)) =
      z ^ 2 * (y i * η j i)
    calc
      _ = z * diff x (ξ j) (N i) - z * y i * diff x (ξ j) Z := by
        unfold diff
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_sub, map_mul, map_mul, hN, hZ]
        ring
      _ = _ := by rw [hd]; ring
  have hB : B.det = (∏ i : Fin d, y i) * det d η :=
    Matrix.det_mul_row (fun i : Fin d => y i.val) (block d η)
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, hB, Fintype.card_fin] at he'
  rw [clearedJacobian, AlgHom.map_det, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hξ, mul_comm]
  exact he'.trans (by ring)

end

open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem estimate {k : ℕ} (hb : Jacobian.IntegerJacobianEstimate k) : Estimate (exp^[k]) := by
  intro d s n c H D hd hs hdn hsn hn hc hH hlarge hD
    x avoid hx ξ z t hξ hz hj y η hη hy hnumer f hf
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  -- Recover the integers and polynomials.
  choose X hX using fun i : Fin d => (hx i i.isLt).1
  choose Y hY using fun (a : Fin s) (i : Fin d) => (hy a a.isLt i i.isLt).1
  obtain ⟨Z, hdZ, hcZ, hZ, hdifZ⟩ := hj
  choose t' hj' ht' using fun (a : Fin s) (i : Fin d) => hnumer a a.isLt i i.isLt
  choose N hdN hcN hN hdifN using hj'

  -- Change of Jacobian.
  let r := (z ^ 2) ^ d / det d ξ
  have jac (a : Fin s) :
      (eval X (clearedJacobian Z (N a)) : ℚ) =
        r * det d (η a) * ∏ i : Fin d, y a i := by
    rw [cast_eval X hX]
    refine ev_clearedJac hξ hZ (hN a) ?_
    intro i j
    rw [hdifN a i j j.isLt, hdifZ j j.isLt, ht' a i j j.isLt]
  have hy0 (a : Fin s) (i : Fin d) : y a i ≠ 0 := (hy a a.isLt i i.isLt).2.1
  have jac_ne (a : Fin s) : (eval X (clearedJacobian Z (N a)) : ℚ) ≠ 0 := by
    have hr : r ≠ 0 := div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) hξ
    rw [jac]
    exact mul_ne_zero (mul_ne_zero hr (hη a a.isLt))
      (Finset.prod_ne_zero_iff.mpr fun i _ => hy0 a i)

  -- Express the mean as the left side of the integer Jacobian bound.
  choose chart hchart using show ∀ v, ∃ a : Fin s,
      f v = logv v (det d (η a)) - cost d (y a) v from by
    intro v
    obtain ⟨a, ha, e⟩ := hf v
    exact ⟨⟨a, ha⟩, e⟩
  have loc (v : Place ℚ) :
      log (v.abv (eval X (clearedJacobian Z (N (chart v))))) -
        arch v (∑ i, log |(Y (chart v) i : ℝ)|) =
      logv v r + f v := by
    rw [hchart v]
    exact OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.local_identity v (y := fun i : Fin d => y (chart v) i)
      (hY _) (jac_ne _) (jac _)
  have hf' : HasMean f (RealWorld.mean f) :=
    Light.hasMean (show Light ⇑f from f.hasFiniteSupport)
  have hmean := ((hasMean_logv r).add hf').eq
  rw [zero_add, ← _root_.funext loc] at hmean
  rw [← hmean]

  -- Now apply the bound.
  refine hb n c H hn hc hlarge
    (by simpa using hdn) (by simpa using hsn) Z N hdZ hdN
    ?_ ?_ X Y ?_ ?_ ?_ ?_ (fun a => Int.cast_ne_zero.mp (jac_ne a)) ?_ ?_ chart
  · intro m
    rw [← Int.norm_eq_abs]
    exact (norm_coeff_le ..).trans hcZ
  · intro a i m
    rw [← Int.norm_eq_abs]
    exact (norm_coeff_le ..).trans (hcN a i)
  · intro i
    apply abs_le_exp
    rw [hX]
    exact (hx i i.isLt).2
  · intro a i
    apply abs_le_exp
    rw [hY]
    exact (hy a a.isLt i i.isLt).2.2
  · intro a i
    apply (Int.cast_ne_zero (α := ℚ)).mp
    rw [hY]
    exact hy0 a i
  · apply (Int.cast_ne_zero (α := ℚ)).mp
    rwa [cast_eval X hX, hZ]
  · intro a i
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, cast_eval X hX, cast_eval X hX, hN, hZ, hY]
  · intro p hp hd
    exact eval_ne_zero_of_pair avoid X hX hp (Nat.cast_le.mp (hd.trans hD))
      (div_nonneg hH (zero_le_one.trans hc))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
