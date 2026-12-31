module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth profile for Gauss interpolation

Separated short blocks (tiny spacing), decreasing sampled depths.
Fees (scalar exponents) shortened by using depths dropping rapidly
towards base `c`. Pair fee leaves strict surplus off diagonal.
The `clear` bound lets us work through one exact duration `d`
for all pairs, after prepaying thickness at the edge.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

variable {P : Type}

structure Ramp (v : P → ℝ) (c t d a b : ℝ) (n : ℕ) where
  z : ℕ → P
  s : ℕ → ℝ
  row : ℕ → ℝ
  col : ℕ → ℝ
  width : b ≤ a
  s0 : ∀ i, 0 ≤ s i
  v0 : ∀ i, c < v (z i)
  v2 : ∀ i, v (z i) ≤ 2*c
  row0 : ∀ i < n, 0 ≤ row i
  col_min : ∀ i, (v (z i)-c)*b ≤ col i + c*s i
  diag : ∀ i, col i + row i + v (z i)*s i = t
  off : ∀ i < n, ∀ j < n, i ≠ j →
    t < col i + row j + v (z j)*s i - max (v (z i)-v (z j)) 0 * b
  clear : ∀ i < n, ∀ j < n, v (z i)*b + d ≤ col i + row j + c*(a-b)

variable {v : P → ℝ} {c t d a b : ℝ} {n : ℕ}

private lemma rapid (sample : ∀ r : ℝ, 0 < r → ∃ x, c < v x ∧ v x - c < r)
    {p g : ℝ} (hp : 0 < p) (hg : 0 < g) (ha : 0 < a) :
    ∃ z : ℕ → P, (∀ i, c < v (z i)) ∧ (∀ i, v (z i) - c < p) ∧
      StrictAnti (fun i => v (z i)) ∧
      ∀ i j, i < j → (v (z j)-c)*a < (v (z i)-c)*g := by
  let small (x : P) := c < v x ∧ v x - c < p
  let drops (x y : P) := v y < v x ∧ (v y-c)*a < (v x-c)*g
  obtain ⟨x, hx⟩ := sample p hp
  have step (x : {x // small x}) : ∃ y : {x // small x}, drops x y := by
    have : 0 < v x - c := sub_pos.mpr x.property.1
    obtain ⟨y, hy⟩ := sample (min (v x - c) ((v x-c)*g/a)) (by positivity)
    rw [lt_min_iff, lt_div_iff₀ ha] at hy
    exact ⟨⟨y, hy.1, hy.2.1.trans x.property.2⟩,
      sub_lt_sub_iff_right _ |>.mp hy.2.1, hy.2.2⟩
  choose next spec using step
  let f : ℕ → {x // small x} := Nat.rec ⟨x, hx⟩ (fun _ => next)
  have drop : ∀ i : ℕ, drops (f i).val (f (i+1)).val := fun i => spec (f i)
  have anti : StrictAnti (fun i => v (f i).val) := strictAnti_nat_of_succ_lt (fun i => (drop i).1)
  refine ⟨fun i => (f i).val, fun i => (f i).property.1, fun i => (f i).property.2, anti, ?_⟩
  intro i j hij
  apply lt_of_le_of_lt _ (drop i).2
  gcongr
  exact anti.antitone hij

/-- Pick blocks at `s_i` with common spacing `m` just larger than b.
Column fee t/2 − c⋅s_i + excess_i⋅m. Row fee
t/2 − excess_i⋅(s_i+m). -/
lemma ramp_exists (sample : ∀ r : ℝ, 0 < r → ∃ x, c < v x ∧ v x - c < r)
    (hc : 0 < c) (ht : 0 < t) (hd : 0 < d) (hb : 0 < b) (hb1 : b ≤ 1)
    (hn : 0 < n) (ha : a = n*b + (4 + d/c)) :
    Nonempty (Ramp v c t d a b n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have width : b ≤ a := by
    linarith only [hb1, ha, mul_pos hn' hb, div_pos hd hc]
  have ha' : 0 < a := hb.trans_le width
  let m := b + 1/n
  have bm : b < m := lt_add_of_pos_right _ (by positivity)
  have mp := hb.trans bm
  let s (i : ℕ) := i*m
  have space {i j : ℕ} (h : i < j) : s i + m ≤ s j := by
    simpa [s, add_mul] using
      mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ j by exact_mod_cast h) mp.le
  have endpt : s n = a-3-d/c := by
    unfold s m
    rw [mul_add, mul_one_div_cancel hn'.ne', ha]
    ring
  have s0 (i : ℕ) : 0 ≤ s i := by unfold s; positivity
  have s1 {i : ℕ} (h : i < n) : s i + m ≤ a := by
    linarith only [space h, endpt, div_pos hd hc]
  obtain ⟨z, hz, hz', anti, drop⟩ :=
    rapid sample (show 0 < min c (t/2/a) by positivity) (sub_pos.mpr bm) ha'
  let r i := t/2 - (v (z i)-c)*(s i + m)
  let k i := t/2 - c*s i + (v (z i)-c)*m
  have pos i := sub_pos.mpr (hz i)
  have vmax i : v (z i) ≤ 2*c := by linarith only [(lt_min_iff.mp (hz' i)).1]
  have r0 i (hi : i < n) : 0 ≤ r i :=
    sub_nonneg.mpr <| (mul_le_mul_of_nonneg_left (s1 hi) (pos i).le).trans <|
      ((lt_div_iff₀ ha').mp (lt_min_iff.mp (hz' i)).2).le
  have kmin i : (v (z i)-c)*b ≤ k i + c*s i := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_left bm.le (pos i).le, ht]
  refine ⟨⟨z, s, r, k, width, s0, hz, vmax, r0, kmin, ?_, ?_, ?_⟩⟩
  · intro i; unfold k r; ring
  · intro i hi j hj h
    unfold k r
    rcases h.lt_or_gt with ij|ji
    · rw [max_eq_left (sub_nonneg.mpr (anti ij).le)]
      have edge : s j + m - s i - b ≤ a := by linarith only [s1 hj, s0 i, hb]
      linarith only [mul_le_mul_of_nonneg_left edge (pos j).le, drop i j ij]
    · rw [max_eq_right (sub_nonpos.mpr (anti ji).le)]
      linarith only [mul_pos (pos i) mp,
        mul_le_mul_of_nonneg_left (space ji) (pos j).le]
  · intro i hi j hj
    have deep : s i + 2*b + d/c ≤ a := by
      linarith only [space hi, endpt, hb1, mp]
    linarith only [r0 j hj, kmin i, mul_le_mul_of_nonneg_left deep hc.le,
      div_mul_cancel₀ d hc.ne']

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
