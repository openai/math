module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-score balancing for optimal rearrangement

The separation step in price:arcs:optimal, at the level of a
semigroup. Slightly more elementary: connectedness of the possible
weights gives a weight and two good trials (one winning each
coordinate), which can be added repeatedly until both coordinates
win.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear

open Filter Set

/-- Achievable log scores at a positive length. -/
structure Balance (R : ℕ → ℝ → ℝ → Prop) (M : ℝ) : Prop where
  pos {n x y} : R n x y → 0 < n
  add {n x y m z w} : R n x y → R m z w → R (n + m) (x + z) (y + w)
  cap {n x y} : R n x y → x ≤ n * M ∧ y ≤ n * M
  good : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
    ∃ x y, R n x y ∧ n * δ < a * x + (1 - a) * y

namespace Balance
variable {R : ℕ → ℝ → ℝ → Prop} {M : ℝ} (h : Balance R M)
include h

private lemma overlap :
    ∃ a ∈ Ioo (0 : ℝ) 1,
      (∃ n x y, R n x y ∧ 0 < x ∧ 0 < a * x + (1 - a) * y) ∧
      ∃ n x y, R n x y ∧ 0 < y ∧ 0 < a * x + (1 - a) * y := by
  obtain ⟨δ, pos, k⟩ := h.good
  let U (p : ℝ → ℝ → Prop) : Set ℝ :=
    {a | ∃ n x y, R n x y ∧ p x y ∧ 0 < a * x + (1 - a) * y}
  have op p : IsOpen (U p) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨n, x, y, r, w, s⟩
    have c : Continuous (fun b => b * x + (1 - b) * y) := by fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds s)] with b t
    exact ⟨_, _, _, r, w, t⟩
  have c : Continuous (fun b => b * M) := by fun_prop
  have z : (0 : ℝ) * M < δ := by simpa
  have l : ContinuousWithinAt (fun b => b * M) (Ioi 0) 0 := c.continuousWithinAt
  obtain ⟨b, hb, lt⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, b * M < δ :=
    (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (l.eventually (gt_mem_nhds z))).exists
  refine isPreconnected_Ioo _ _ (op (fun x _ => 0 < x)) (op (fun _ y => 0 < y)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨n, x, y, r, s⟩ := (k a ha).exists
    have t := (mul_nonneg (Nat.cast_nonneg _) pos.le).trans_lt s
    rcases lt_or_ge 0 x with q|q
    · exact Or.inl ⟨_, _, _, r, q, t⟩
    · refine Or.inr ⟨_, _, _, r, ?_, t⟩
      by_contra! e
      exact t.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.1.le q)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2.le) e))
  · have ha : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hb.2, sub_lt_self _ hb.1⟩
    obtain ⟨n, x, y, r, s⟩ := (k _ ha).exists
    refine ⟨_, ha, _, _, _, r, ?_, (mul_nonneg (Nat.cast_nonneg _) pos.le).trans_lt s⟩
    by_contra! e
    linarith only [mul_nonpos_of_nonneg_of_nonpos ha.1.le e, s,
      mul_le_mul_of_nonneg_left (h.cap r).2 hb.1.le,
      mul_le_mul_of_nonneg_left lt.le (Nat.cast_nonneg (α := ℝ) n)]
  · obtain ⟨n, x, y, r, s⟩ := (k _ hb).exists
    refine ⟨_, hb, _, _, _, r, ?_, (mul_nonneg (Nat.cast_nonneg _) pos.le).trans_lt s⟩
    by_contra! e
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.2.le) e, s,
      mul_le_mul_of_nonneg_left (h.cap r).1 hb.1.le,
      mul_le_mul_of_nonneg_left lt.le (Nat.cast_nonneg (α := ℝ) n)]

private lemma block : ∃ n x y, R n x y ∧ 0 < x ∧ 0 < y := by
  obtain ⟨a, ha, ⟨n, x, y, r, px, s⟩, m, z, w, t, pw, q⟩ := h.overlap
  by_contra! bad
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 - a) * w / (a * x + (1 - a) * y))
  have rep (j : ℕ) : ∃ l u v, R l u v ∧ 0 < u ∧
      j * (a * x + (1 - a) * y) < a * u + (1 - a) * v := by
    induction j with
    | zero => exact ⟨_, _, _, r, px, by simpa⟩
    | succ j ih =>
      obtain ⟨l, u, v, f, pu, g⟩ := ih
      exact ⟨_, _, _, h.add f r, add_pos pu px, by push_cast; linarith only [g]⟩
  obtain ⟨l, u, v, f, pu, g⟩ := rep k
  have grow (j : ℕ) : ∃ l u, R l u (v + j * w) ∧ 0 < u ∧
      (1 - a) * w < a * u + (1 - a) * (v + j * w) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact ⟨_, _, f, pu, ((div_lt_iff₀ s).mp hk).trans g⟩
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      obtain ⟨l, d, e, pd, p⟩ := ih
      refine ⟨_, _, h.add e t, ?_, by linarith only [p, q]⟩
      by_contra! neg
      linarith only [mul_nonpos_of_nonneg_of_nonpos ha.1.le neg, p, q,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2.le) (bad _ _ _ e pd)]
  obtain ⟨j, hj⟩ := exists_nat_gt (-v / w)
  obtain ⟨_, _, e, pd, _⟩ := grow j
  linarith only [(div_lt_iff₀ pw).mp hj, bad _ _ _ e pd]

theorem eventually_win : ∀ᶠ n in atTop, ∃ x y, R n x y ∧ 0 < x ∧ 0 < y := by
  obtain ⟨k, u, v, f, pu, pv⟩ := h.block
  have pk := h.pos f
  have pk' : 0 < (k : ℝ) := by exact_mod_cast pk
  let d : ℝ := min u v / k
  have dk : k * d = min u v := mul_div_cancel₀ _ pk'.ne'
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, ∃ x y, R n x y := by
    obtain ⟨_, _, g⟩ := h.good
    exact eventually_atTop.mp ((g (1 / 2) (by constructor <;> norm_num)).mono
      (by rintro _ ⟨_, _, r, _⟩; exact ⟨_, _, r⟩))
  choose! x y r using hN
  let gap (n : ℕ) := min (x n) (y n) - n * d
  obtain ⟨b, hb⟩ := ((finite_Iio (N + k)).image gap).bddBelow
  have fill n (nn : N ≤ n) : ∃ a c, R n a c ∧ b + n * d ≤ a ∧ b + n * d ≤ c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n (N + k) with lt|ge
      · have he : b ≤ gap n := hb ⟨n, lt, rfl⟩
        exact ⟨_, _, r n nn, le_min_iff.mp (le_sub_iff_add_le.mp he)⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n=m + k := ⟨n - k, by omega⟩
        obtain ⟨a, c, t, p, q⟩ := ih m (by omega) (by omega)
        rw [Nat.cast_add, add_mul, dk, ← add_assoc]
        exact ⟨_, _, h.add t f, add_le_add p (min_le_left ..), add_le_add q (min_le_right ..)⟩
  have pd : 0 < d := div_pos (lt_min pu pv) pk'
  obtain ⟨l, hl⟩ := exists_nat_gt (-b / d)
  filter_upwards [eventually_ge_atTop l, eventually_ge_atTop N] with n nl nn
  obtain ⟨a, c, t, p, q⟩ := fill n nn
  have g := (div_lt_iff₀ pd).mp (hl.trans_le (Nat.cast_le.mpr nl))
  exact ⟨_, _, t, by linarith only [g, p], by linarith only [g, q]⟩

end Balance

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear
