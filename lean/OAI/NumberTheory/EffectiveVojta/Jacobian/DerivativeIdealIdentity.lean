module

public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.FieldTheory.Perfect
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealDescent

/-!
# A polynomial identity in the derivative ideal

`identity` gives the elimination step in the gluing argument. Compared with
the manuscript's elimination lemma, it allows smaller derivative weight and
looser degree bounds, with an explicit lower bound on the characteristic.

We apply the high-index projection method from `OAI.NumberTheory.ABC.Zero`
at full Witt length. `DerivativeIdealFiltration` tracks membership of
Frobenius powers of derivatives in a fixed ideal, including degree bounds
for the multipliers. In the product rule one factor in each summand supplies
membership. The other can be absorbed into the multipliers.

`DerivativeIdealDescent` uses Wronskians to annihilate the tangent derivatives
at level `k > 0`. Raising to a bounded power, differentiating and taking
a Frobenius root lowers the level from `k` to `k - 1` and the index bound
from `p ^ k` to `p ^ (k - 1)`. At level zero the degree bound forces the
resulting polynomial to depend only on base slots. Its certified ideal
membership yields the required polynomial identity.

We start with a fourth power and bound the degree cost of descent by a
triple exponential in the initial parameter.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (jump rise)
open Real (exp)

/-! ## Degree bounds for the descent

We control (quantity + 1) by *double* exponentials, absorbing squarings
by increments in the argument.
-/

private theorem exp_lower {x : ℝ} (hx : 10 ≤ x) :
    x + x * (x + 1) ≤ exp x := by
  have hx₀ : 0 ≤ x := by linarith
  calc
    _ = x * (x + 2) := by ring
    _ ≤ x * (x ^ 2 / 6) := by gcongr; nlinarith
    _ = x ^ 3 / Nat.factorial 3 := by norm_num [Nat.factorial]; ring
    _ ≤ exp x := Real.pow_div_factorial_le_exp x hx₀ 3

private theorem exp_step (x : ℝ) :
    exp (exp x) * exp (exp x) ≤ exp (exp (x + 1)) := by
  rw [← Real.exp_add, Real.exp_add x, ← mul_two]
  gcongr
  simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1

private theorem bound_jump {x : ℝ} {n : ℕ} (h : (n : ℝ) + 1 ≤ exp (exp x)) (b : ℕ) :
    (jump^[b] n : ℝ) + 1 ≤ exp (exp (x + b)) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    apply le_trans _ (exp_step _)
    refine le_trans ?_ (mul_le_mul ih ih (by positivity) (by positivity))
    rw [jump, Nat.cast_mul, Nat.cast_add_one]
    rw [mul_add, mul_one]
    gcongr
    simp

private theorem bound_rise {a : ℝ} {b k : ℕ} (ha : 10 ≤ a) (hb : b ≤ a) (hk : k ≤ a) :
    ((rise b)^[k] ⌈4 * a⌉₊ : ℝ) ≤ exp^[3] a := by
  have ha₀ : 0 ≤ a := by linarith
  have base : 4 * a + 2 ≤ exp (exp a) := by
    have h : 4 * a + 2 ≤ a + a * (a + 1) := by nlinarith only [ha]
    linarith only [h, exp_lower ha, Real.add_one_le_exp (exp a)]
  have aux (i : ℕ) :
      ((rise b)^[i] ⌈4 * a⌉₊ : ℝ) + 1 ≤ exp (exp (a + i * (b + 1 : ℝ))) := by
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]
      linarith only [base, Nat.ceil_lt_add_one (show 0 ≤ 4 * a by positivity)]
    | succ i ih =>
      have hf : 2 * (b + 1 : ℝ) ≤ exp (exp (a + i * (b + 1 : ℝ) + b)) := by
        apply le_trans (le_trans (by linarith only [ha, hb]) base)
        gcongr
        rw [add_assoc]
        exact le_add_of_nonneg_right (by positivity)
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul,
        ← add_assoc, ← add_assoc]
      apply le_trans _ (exp_step _)
      refine le_trans ?_ (mul_le_mul hf (bound_jump ih b) (by positivity) (by positivity))
      rw [rise, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one]
      rw [mul_add (2 * _), mul_one]
      gcongr
      linarith only [Nat.cast_nonneg (α := ℝ) b]
  refine (le_add_of_nonneg_right zero_le_one).trans ((aux k).trans ?_)
  change _ ≤ exp (exp (exp a))
  gcongr
  apply le_trans _ (exp_lower ha)
  gcongr

/-! ## The identity -/

/-- Suppose `a ≥ 10` and `p` is a prime larger than the triple exponential
of `a`. Let `K` be a perfect field of characteristic `p`, and `f` a nonzero
scalar polynomial over `K` on a finite tuple of length-`s` Witt vectors
(`s ≥ 1`). Assume the tuple size and Witt length are at most `a`, and `f`
has weighted degree at most `a * P` with `P = p ^ (s - 1)`.

Then there's a nonzero ordinary polynomial `g` such that `g` in the `P`-th
powers of the base slots lies in the ideal of invariant derivatives of
`f` through weight `P / 4`. Moreover `g` has degree bounded by the triple
exponential, and the ideal membership has multipliers of weighted degree
at most that bound times `P`. -/
public theorem identity (a : ℝ) (ha : 10 ≤ a)
    (σ : Type*) [Fintype σ] (hσ : Fintype.card σ ≤ a)
    (s : ℕ) [NeZero s] (hs : s ≤ a)
    (p : ℕ) [Fact p.Prime] (hp : exp^[3] a < p)
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (hf : f ≠ 0) (hd : Deg (wt p) (a * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ exp^[3] a ∧
      ∃ (I : Finset (σ × Fin s →₀ ℕ)) (R : (σ × Fin s →₀ ℕ) → WP σ s K),
        (∀ i ∈ I, Finsupp.weight (wt p) i ≤ (p : ℝ) ^ (s - 1) / 4 ∧
          Deg (wt p) (exp^[3] a * (p : ℝ) ^ (s - 1)) (R i)) ∧
        aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g = ∑ i ∈ I, R i * invDeriv p i f := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  let k := s - 1
  let A := ⌈4 * a⌉₊
  have hk : k < s := Nat.sub_lt (NeZero.pos s) (by decide)
  have hr := bound_rise ha hσ ((Nat.cast_le (α := ℝ)).mpr hk.le |>.trans hs)
  have hrp := (Nat.cast_lt (α := ℝ)).mp (hr.trans_lt hp)
  -- Raise to the fourth power for index p ^ k, then descend.
  have hstart : DerivativeCertificate p f 0 (A * (p : ℝ) ^ k) ((p : ℝ) ^ k) (f ^ 4) := by
    refine ((DerivativeCertificate.initial (by positivity) hd).pow 4).mono ?_ ?_
    · rw [← mul_assoc, Nat.cast_ofNat]
      gcongr
      exact Nat.le_ceil _
    · rw [Nat.cast_ofNat]
      exact le_of_eq (by dsimp only [k]; ring)
  obtain ⟨g, hg, hdeg, R, hR, heq⟩ :=
    project k A hk (Nat.zero_add _) hrp (pow_ne_zero _ hf) hstart
  refine ⟨g, hg, le_trans (by exact_mod_cast hdeg) hr, derivativeIndices p f, R, ?_, heq⟩
  intro i hi
  refine ⟨(Finset.mem_filter.mp hi).2, (hR i).mono ?_⟩
  rw [mul_comm]
  gcongr

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
