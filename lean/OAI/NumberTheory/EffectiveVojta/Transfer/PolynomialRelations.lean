module

public import OAI.NumberTheory.EffectiveVojta.Transfer.PolynomialJet
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Recognizing polynomial relations

In a model we'll need nonvanishing of every *internal* polynomial of standard-bounded
degree with small coefficients at a point `x` externally algebraically independent over
the small field. We use the following simple predicate: a pair of values obtained by
bounded-depth expressions evaluated at `x` and `y`. Its key property is the recursion;
in the transfer this will let us realize the pair as evaluations of an external polynomial.

In the ordinary world we show that requiring the second output to equal zero whenever
the first is zero ensures nonvanishing in the relevant range. The second evaluation is
convenient as a witness that a polynomial is really nonzero; no need to identify any
particular coefficient.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith

/-- A pair of evaluations on a bounded-depth expression. -/
def Pair (d : ℕ) (x y : ℕ → ℚ) (L : ℝ) : ℕ → ℚ → ℚ → Prop
  | 0, a, b => a = b ∧ height a ≤ L
  | n + 1, a, b =>
    Pair d x y L n a b ∨
    (∃ u v s t, Pair d x y L n u v ∧ Pair d x y L n s t ∧ a = u + s ∧ b = v + t) ∨
    (∃ u v i, Pair d x y L n u v ∧ i < d ∧ a = u * x i ∧ b = v * y i)

variable {d n D : ℕ} {x y : ℕ → ℚ} {L : ℝ}

private theorem Pair.mono {a b : ℚ} (p : Pair d x y L n a b) (h : n ≤ D) :
    Pair d x y L D a b := by
  induction D, h using Nat.le_induction with
  | base => exact p
  | succ _ _ ih => rw [Pair]; exact .inl ih

private theorem pair_monomial (m : Fin d →₀ ℕ) (z : ℤ) (hz : height (z : ℚ) ≤ L) :
    Pair d x y L m.degree (ev x (monomial m z)) (ev y (monomial m z)) := by
  induction m using Finsupp.induction_single_one with
  | zero =>
    rw [map_zero, Pair, show monomial 0 z = (C z : MvPolynomial (Fin d) ℤ) from rfl]
    simpa [ev] using hz
  | step m i ih =>
    rw [map_add, Finsupp.degree_single, monomial_add_single, pow_one, map_mul, map_mul, Pair]
    exact .inr (.inr ⟨_, _, i.val, ih, i.isLt, by simp [ev], by simp [ev]⟩)

private theorem pair_sum {ι : Type} (s : Finset ι) (a b : ι → ℚ)
    (h : ∀ i ∈ s, Pair d x y L n (a i) (b i)) (hL : 0 ≤ L) :
    Pair d x y L (n + s.card) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    apply Pair.mono _ (Nat.zero_le _)
    rw [Pair, ← Int.cast_zero (R := ℚ), height_intCast]
    simpa using hL
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, Finset.card_insert_of_notMem hs, ← add_assoc,
      Pair]
    exact .inr (.inl ⟨_, _, _, _,
      (h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right ..),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), rfl, rfl⟩)

variable {p : MvPolynomial (Fin d) ℤ}

private theorem pair_ev (hd : p.totalDegree ≤ D) (hL : 0 ≤ L)
    (hc : ∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp L) :
    Pair d x y L (D + (D + 1) ^ d) (ev x p) (ev y p) := by
  have hc' (m) : height ((p.coeff m : ℤ) : ℚ) ≤ L := by
    rw [height_intCast, log_le_iff_le_exp (by positivity), Int.norm_eq_abs]
    exact max_le (one_le_exp hL) (hc _)
  have hs : p.support.card ≤ (D + 1) ^ d := by
    apply p.card_support_le.trans
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hd _) _
  apply Pair.mono _ (Nat.add_le_add_left hs D)
  conv => arg 6; rw [p.as_sum, map_sum]
  conv => arg 7; rw [p.as_sum, map_sum]
  exact pair_sum _ _ _ (fun m hm =>
    (pair_monomial m _ (hc' m)).mono ((degree_le_totalDegree hm).trans hd)) hL

theorem cast_eval (z : Fin d → ℤ) (hz : ∀ i, (z i : ℚ) = x i) :
    (eval z p : ℚ) = ev x p := by
  change Int.castRingHom ℚ (eval z p) = _
  rw [map_eval, eval_map,
    show ⇑(Int.castRingHom ℚ) ∘ z = (fun i => x i.val) from _root_.funext hz]
  rfl

theorem eval_ne_zero_of_pair
    (avoid : ∀ y b, Pair d x y L (D + (D + 1) ^ d) 0 b → b = 0)
    (z : Fin d → ℤ) (hz : ∀ i, (z i : ℚ) = x i)
    (hp : p ≠ 0) (hd : p.totalDegree ≤ D) (hL : 0 ≤ L)
    (hc : ∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp L) :
    eval z p ≠ 0 := by
  intro he
  have hx : ev x p = 0 := by rw [← cast_eval z hz, he, Int.cast_zero]
  apply hp
  apply MvPolynomial.funext
  intro w
  let y : ℕ → ℚ := fun i => if h : i < d then w ⟨i, h⟩ else 0
  have hwy : ∀ i, (w i : ℚ) = y i := by intro i; simp [y, i.isLt]
  apply Int.cast_injective (α := ℚ)
  rw [map_zero, Int.cast_zero, cast_eval w hwy]
  exact avoid y _ (hx ▸ pair_ev hd hL hc)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
