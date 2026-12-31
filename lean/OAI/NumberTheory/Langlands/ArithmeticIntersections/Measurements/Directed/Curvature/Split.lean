module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Scheme.Code
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Halve

/-!
# Weighted splitting

D:split. `weighted_split` estimates rank error and
weighted complexity simultaneously. The induction assigns calls after a halving
scheme errors proportional to the half-scale costs on their masks.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Real
open scoped symmDiff

/-- Sum a family of bounds using positive costs whose sum is bounded by `A`. -/
private lemma allocate {ι : Type} [Fintype ι] {x y : ι → ℝ} {A B L : ℝ}
    (hs : ∑ i, x i ≤ A) (hA : 0 < A) (hB : 0 ≤ B)
    (hy : ∀ i, L * A * y i ≤ B * x i) :
    L * ∑ i, y i ≤ B := by
  apply le_of_mul_le_mul_right _ hA
  calc
    _ = L * A * ∑ i, y i := by ring
    _ ≤ B * ∑ i, x i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hy i
    _ ≤ B * A := mul_le_mul_of_nonneg_left hs hB

private lemma dyadic {R : ℝ} (hR : 1 ≤ R) :
    ∃ k : ℕ, 2 * R ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 4 * R := by
  obtain ⟨k, h, h'⟩ := exists_nat_pow_near (show 1 ≤ 2 * R by linarith)
    (show (1 : ℝ) < 2 by norm_num)
  exact ⟨k + 1, h'.le, by rw [pow_succ]; linarith⟩

variable {F : Type*} [Field F] {J X : Type} [Fintype X] (S : Finset J → Matrix X X F)

private lemma rank_bind_le (I : Finset J) (c : Scheme F J) (d : c.idx → Scheme F J) :
    ((S I - (c.bind d).mat S).rank : ℝ) ≤
      (S I - c.mat S).rank + (∑ i, ((S (c.mask i) - (d i).mat S).rank : ℝ)) := by
  norm_cast
  have he : S I - (c.bind d).mat S =
      (S I - c.mat S) + ∑ i, c.coeff i • (S (c.mask i) - (d i).mat S) := by
    simp_rw [smul_sub]
    rw [Scheme.mat_bind, Finset.sum_sub_distrib]
    unfold Scheme.mat
    abel
  rw [he]
  exact (rank_add_le ..).trans (Nat.add_le_add_left ((rank_sum_le ..).trans
    (Finset.sum_le_sum fun i _ => rank_smul_le ..)) _)

variable [DecidableEq J] [DecidableEq X]
  (hS : ∀ I H, S (I ∆ H) = S I * S H)
  (h0 : S ∅ = 1)
include hS h0

private lemma first (I : Finset J) (t : J → ℝ) (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ c : Scheme F J, ∑ i, (c.mask i).prod (fun j => cosh (t j / 2 ^ k)) ≤
      4 * R * (I.prod (fun j => cosh (t j / 2 ^ (k + 1)))) ^ 2 ∧
      2 * R * (S I - c.mat S).rank ≤ Fintype.card X := by
  obtain ⟨m, hl, hu⟩ := dyadic hR
  obtain ⟨c, -, -, hw, hr⟩ := halve S hS h0 (fun j => cosh (t j / 2 ^ k)) I m
  refine ⟨c, hw.trans ?_, ?_⟩
  · have he (t : ℝ) : (1 + cosh (t / 2 ^ k)) / 2 = cosh (t / 2 ^ (k + 1)) ^ 2 := by
      have : t / 2 ^ k = 2 * (t / 2 ^ (k + 1)) := by rw [pow_succ, ← div_div]; ring
      rw [this, cosh_two_mul]
      linarith [cosh_sq_sub_sinh_sq (t / 2 ^ (k + 1))]
    rw [← Finset.prod_const, ← Finset.prod_div_distrib]
    simp_rw [he]
    rw [Finset.prod_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · exact (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans (by exact_mod_cast hr)

/-- Weighted splitting with reciprocal rank budget `R` and scale `b=2 ^ k`. -/
public lemma weighted_split (t : J → ℝ) (k : ℕ) (I : Finset J) (R : ℝ) (hR : 1 ≤ R) :
    ∃ c : Scheme F J,
      8 * R * c.cost (fun H => H.prod (fun j => cosh (t j))) ≤
        (8 * R * I.prod (fun j => cosh (t j / 2 ^ k))) ^ (2 ^ k) ∧
      R * (S I - c.mat S).rank ≤ Fintype.card X := by
  induction k generalizing I R with
  | zero => exact ⟨.single I, by simp, by simp⟩
  | succ k ih =>
    let K := I.prod (fun j => cosh (t j / 2 ^ (k + 1)))
    let A := 4 * R * K ^ 2
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hK : 0 < K := Finset.prod_pos (fun _ _ => cosh_pos _)
    have hA : 0 < A := by unfold A; positivity
    obtain ⟨c, hs, hr⟩ := first S hS h0 I t k hR
    let x (i : c.idx) := (c.mask i).prod (fun j => cosh (t j / 2 ^ k))
    have hx (i) : 0 < x i := Finset.prod_pos (fun _ _ => cosh_pos _)
    change ∑ i, x i ≤ A at hs

    let r (i) := 2 * R * A / x i
    have hrx (i) : r i * x i = 2 * R * A := div_mul_cancel₀ _ (hx i).ne'
    have hr1 (i) : 1 ≤ r i := by
      rw [← mul_le_mul_iff_of_pos_right (hx i), one_mul, hrx]
      calc
        _ ≤ ∑ i, x i := Finset.single_le_sum (f := x) (fun j _ => (hx j).le) (Finset.mem_univ _)
        _ ≤ A := hs
        _ ≤ _ := le_mul_of_one_le_left hA.le (by linarith)
    choose d hw hrd using fun i => ih (c.mask i) _ (hr1 i)
    refine ⟨c.bind d, ?_, ?_⟩
    · rw [Scheme.cost_bind]
      apply allocate hs hA (by positivity)
      intro i
      have hi := hw i
      change _ ≤ (8 * r i * x i) ^ (2 ^ k) at hi
      have : 8 * r i * x i = (8 * R * K) ^ 2 := by
        rw [mul_assoc, hrx]
        unfold A
        ring
      rw [this, ← pow_mul, ← pow_succ'] at hi
      have h := mul_le_mul_of_nonneg_right hi (hx i).le
      rw [mul_right_comm _ ((d i).cost _), mul_assoc 8 (r i), hrx] at h
      change _ ≤ (8 * R * K) ^ (2 ^ (k + 1)) * x i
      have h0 : 0 ≤ (8 * R * K) ^ (2 ^ (k + 1)) * x i := by have := hx i; positivity
      linarith only [h, h0]
    · refine (mul_le_mul_of_nonneg_left (rank_bind_le ..) hR0.le).trans ?_
      have hh : 2 * R * (∑ i, ((S (c.mask i) - (d i).mat S).rank : ℝ)) ≤ Fintype.card X := by
        apply allocate hs hA (by positivity)
        intro i
        rw [← hrx i, mul_right_comm (r i)]
        exact mul_le_mul_of_nonneg_right (hrd i) (hx i).le
      linarith only [hh, hr]

public lemma uniform_split (t : ℝ) (k : ℕ) (I : Finset J) (R : ℝ) (hR : 1 ≤ R) :
    ∃ c : Scheme F J,
      8 * R * c.weight (cosh t) ≤ (8 * R * cosh (t / 2 ^ k) ^ I.card) ^ (2 ^ k) ∧
      R * (S I - c.mat S).rank ≤ Fintype.card X := by
  simpa [Scheme.weight_eq] using weighted_split S hS h0 (fun _ => t) k I R hR

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Real
open scoped symmDiff

variable {F : Type*} [Field F]
variable {J : Type} [Fintype J] [DecidableEq J]
  {d : J → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
  (P : (j : J) → Matrix (d j) (d j) F)

/-- Tensor mask operator in coordinates. -/
@[expose] public def maskedTensor (M : Finset J) : Matrix (∀ j, d j) (∀ j, d j) F :=
  Matrix.of fun y x => ∏ j, (if j ∈ M then P j else 1) (y j) (x j)

/-- Weighted splitting lemma for a family of involutions in any characteristic; coordinates. -/
public theorem splitting (hP : ∀ j, P j * P j = 1)
    (t : J → ℝ) {r : ℝ} (hr : 0 ≤ r) {b : ℕ} (hb : ∃ k : ℕ, b = 2^k) :
    ∃ c : Scheme F J,
      (maskedTensor P Finset.univ - c.mat (maskedTensor P)).rank ≤
        exp (-r) * (Fintype.card (∀ j, d j) : ℝ) ∧
      c.cost (fun M => ∏ j ∈ M, cosh (t j)) ≤
        exp (((b : ℝ) - 1) * (r + log 8)) * ∏ j, cosh (t j / b) ^ b := by
  obtain ⟨k,rfl⟩ := hb
  have hadd (M N) : maskedTensor P (M ∆ N) = maskedTensor P M * maskedTensor P N := by
    have h (j : J) : (if j ∈ M ∆ N then P j else 1) =
        (if j ∈ M then P j else 1) * (if j ∈ N then P j else 1) := by
      by_cases hm : j ∈ M <;> by_cases hn : j ∈ N <;>
        simp [Finset.mem_symmDiff,hm,hn,hP]
    ext y x
    simp only [maskedTensor, Matrix.of_apply, h, Matrix.mul_apply,
      Fintype.prod_sum, Finset.prod_mul_distrib]
  have h0 : maskedTensor P ∅ = 1 := by
    ext
    simp [maskedTensor, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  obtain ⟨c, hw, hr'⟩ := weighted_split _ hadd h0 t k Finset.univ (exp r) (one_le_exp hr)
  refine ⟨c, ?_, ?_⟩
  · rw [exp_neg, le_inv_mul_iff₀ (exp_pos r)]
    exact hr'
  · rw [sub_mul, one_mul, exp_sub, exp_nat_mul,
      show exp (r + log 8) = 8 * exp r by rw [exp_add, exp_log (by norm_num), mul_comm]]
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), Finset.prod_pow, ← mul_pow]
    exact hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
