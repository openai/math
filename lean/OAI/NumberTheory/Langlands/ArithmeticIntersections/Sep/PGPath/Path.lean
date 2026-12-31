module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.PG
import Mathlib.Tactic.LinearCombination

/-!
# Lowering scores: numerical lemma

The perturbative estimate of [SP] §4.47. If the cost of the extra columns is very small
in the original tensor, then the cost in tensor powers is small even on the scale
`sqrt n`, provided we center (subtract the volume). Just making the error per site
very small would not suffice.

We use a mesh decreasing the scores gradually. Each step incurs three sources of error:
an absolute deviation of order `sqrt (n p)` times the change in scores, a change of
subgradient times `n` times the change in scores, and the error in the triangle inequality.
The mesh balances the latter two.
-/

public section

open Real

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

/-- Move along a path decreasing some scores with speed 1.
`f q` is the value after time `q`; `w q F` the gain from adding score `F(count)` in the
`n`th tensor power. `L q` will be a directed gap from our centered tensor power to a target.
The `step` hypothesis is a form of the triangle inequality. -/
structure PGPath (n : ℕ) (f : ℝ → ℝ) (w : ℝ → (ℝ → ℝ) → ℝ) (L : ℝ → ℝ) (E : ℝ) : Prop where
  pg (q : ℝ) : PGSingle n (w q)
  linear (q r : ℝ) : w q (fun s ↦ (q - r) * s) = n * (f r - f q)
  step (q r : ℝ) (F : ℝ → ℝ) (h : ∀ s, F s ≤ 0)
    (h' : ∀ s, F s ≤ (q - r) * s + n * (f q - f r)) :
    L q ≤ L r - w q F + E

namespace PGPath

variable {n : ℕ} {f : ℝ → ℝ} {w : ℝ → (ℝ → ℝ) → ℝ} {L : ℝ → ℝ} {E : ℝ}

private theorem subgradient (h : PGPath n f w L E) (hn : 0 < n) :
    ∃ p : ℝ → ℝ, (∀ q, p q ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ q r, (q - r) * p q ≤ f r - f q) ∧
      ∀ q r : ℝ, q ≤ r →
        0 ≤ (r - q) * (p q - p r) ∧
        L q ≤ L r + ((r - q) * √(n * p q) + n * ((r - q) * (p q - p r))) + E := by
  choose p hp hpg using h.pg
  have hsg (q r) : (q - r) * p q ≤ f r - f q := by
    rw [← mul_le_mul_iff_of_pos_left (show 0 < (n : ℝ) by positivity),
      ← h.linear, mul_left_comm]
    have := hpg q ⟨q - r, 0, 0, le_rfl⟩
    unfold PGTest.fn PGTest.bound at this
    simpa using this
  refine ⟨p, hp, hsg, fun q r hqr ↦ ?_⟩
  have hpqr : 0 ≤ p q - p r := by
    rcases hqr.eq_or_lt with rfl | hlt
    · simp
    · exact nonneg_of_mul_nonneg_right (by linarith [hsg q r, hsg r q]) (sub_pos.mpr hlt)
  refine ⟨mul_nonneg (sub_nonneg.mpr hqr) hpqr, ?_⟩
  let t : PGTest := ⟨0, n * p r, r - q, sub_nonneg.mpr hqr⟩
  refine (h.step q r t.fn (fun s ↦ ?_) (fun s ↦ ?_)).trans ?_
  · exact sub_nonpos.mpr ((zero_mul s).le.trans (mul_nonneg t.hd (abs_nonneg _)))
  · simp only [PGTest.fn, t]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (s - n * p r)) t.hd,
      mul_le_mul_of_nonneg_left (hsg r q) (Nat.cast_nonneg n)]
  · have := hpg q t
    dsimp only [PGTest.bound, t] at this
    rw [← mul_sub, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hpqr)] at this
    linarith only [this]

/-- On a finite interval with exact triangle. -/
theorem interval (h : PGPath n f w L 0) (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    L a ≤ L b + 2 * (b - a) * √n := by
  obtain ⟨p, hp, -, hstep⟩ := h.subgradient hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : 1 ≤ √n := Real.one_le_sqrt.mpr hn1
  set d := (b - a) / n
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hind (k : ℕ) :
      L a ≤ L (a + k * d) + (k * d * √n + n * d * (p a - p (a + k * d))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have dx : a + ↑(k + 1) * d - (a + k * d) = d := by push_cast; ring
      have hs := (hstep (a + k * d) (a + ((k + 1 : ℕ) : ℝ) * d)
        (sub_nonneg.mp (dx.symm ▸ hd))).2
      rw [dx] at hs
      push_cast at hs ⊢
      have hb : d * √(n * p (a + k * d)) ≤ d * √n := by
        gcongr
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hp _).2
      linarith only [ih, hs, hb]
  specialize hind n
  rw [show (n : ℝ) * d = b - a by unfold d; field_simp, add_sub_cancel] at hind
  linarith only [hind, mul_le_mul_of_nonneg_left
    (show p a - p b ≤ √n by linarith [(hp a).2, (hp b).1]) (sub_nonneg.mpr hab)]

private theorem mesh_step {t u x y b n N δ : ℝ}
    (hb : 0 < b) (hn : 0 ≤ n) (hnb : n ≤ b ^ 2) (hN : 0 ≤ N) (hδ : 0 ≤ δ)
    (ht : 0 < t) (htu : u - t = 1 / b) (hr : u ≤ 2 * t) (hu : u ≤ 1)
    (hx : x ≤ δ ^ 2 * t ^ 4) (hy : y ≤ δ ^ 2 * u ^ 4)
    (hxy : 0 ≤ (N / t - N - (N / u - N)) * (y - x)) :
    (N / t - N - (N / u - N)) * √(n * y) + n * ((N / t - N - (N / u - N)) * (y - x)) ≤
      b * N * (y / u ^ 2 - x / t ^ 2) + N * (2 * δ + 3 * δ ^ 2) := by
  have htu' : t ≤ u := sub_nonneg.mp (htu.symm ▸ by positivity)
  have hu' : 0 < u := ht.trans_le htu'
  have hs : √(n * y) ≤ b * δ * u ^ 2 := sqrt_le_iff.mpr ⟨by positivity, calc
    _ ≤ n * (δ ^ 2 * u ^ 4) := by gcongr
    _ ≤ b ^ 2 * (δ ^ 2 * u ^ 4) := by gcongr
    _ = _ := by ring⟩
  have he : N / t - N - (N / u - N) = N * (u - t) / (t * u) := by field_simp; ring
  have h1 : (N / t - N - (N / u - N)) * √(n * y) ≤ N * δ * 2 := by
    rw [he, htu]
    apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    field_simp
    linear_combination (N * δ) * hr
  have h2 : n * ((N / t - N - (N / u - N)) * (y - x)) ≤
      b * N * (y / u ^ 2 - x / t ^ 2) + N * (2 * δ ^ 2 + δ ^ 2) := by
    apply (mul_le_mul_of_nonneg_right hnb hxy).trans
    have hdiff : (y - x) / (t * u) =
        y / u ^ 2 - x / t ^ 2 + (u - t) * (y / (u ^ 2 * t) + x / (t ^ 2 * u)) := by
      field_simp; ring
    rw [he, htu, show b ^ 2 * (N * (1 / b) / (t * u) * (y - x)) =
        b * N * ((y - x) / (t * u)) by field_simp,
      hdiff, htu, mul_add, ← mul_assoc (b * N) (1 / b), show b * N * (1 / b)=N by field_simp]
    gcongr
    · apply (div_le_div_of_nonneg_right hy (by positivity)).trans
      field_simp
      linear_combination δ ^ 2 * hr + δ ^ 2 * u * hu
    · apply (div_le_div_of_nonneg_right hx (by positivity)).trans
      field_simp
      linear_combination δ ^ 2 * (t + 1) * htu' + δ ^ 2 * t * hu
  linarith only [h1, h2]

/-- On a positive ray. `N` allows a change of units.
The estimate is useful when `δ` and `E / N` are small. -/
theorem ray (h : PGPath n f w L E) (hn : 0 < n) {N δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (hE : 0 ≤ E) (hl : ∀ q, L q ≤ n * f q) (hf : ∀ q, 0 ≤ f q)
    (hf' : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f (N / t - N - N) ≤ N * (δ ^ 2 * t ^ 4)) :
    L 0 ≤ 2 * √n * (N * (2 * δ + 4 * δ ^ 2) + E) := by
  obtain ⟨p, hp, hsg, hstep⟩ := h.subgradient hn
  let Q (t : ℝ) := N / t - N
  have hs {t} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      N * p (Q t) + f (Q t) ≤ N * (δ ^ 2 * t ^ 4) := by
    have ht' : f (Q t - N) ≤ _ := hf' _ ht
    linear_combination hsg (Q t) (Q t - N) + ht'
  have hsp {t} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : p (Q t) ≤ δ ^ 2 * t ^ 4 := by
    rw [← mul_le_mul_iff_of_pos_left hN]
    linarith only [hs ht, hf (Q t)]
  let b := ⌈√n⌉₊
  have hnb1 : √n ≤ (b : ℝ) := Nat.le_ceil _
  have hn1 : 1 ≤ √n := one_le_sqrt.mpr (by exact_mod_cast hn)
  have hb1 : (1 : ℝ) ≤ b := hn1.trans hnb1
  have hb : (0 : ℝ) < b := lt_of_lt_of_le zero_lt_one hb1
  have hnb : (n : ℝ) ≤ (b : ℝ) ^ 2 := sqrt_le_iff.mp hnb1 |>.2
  have hb2 : (b : ℝ) ≤ 2 * √n := (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans (by linarith)
  set K := N * (2 * δ + 3 * δ ^ 2) + E
  let V (t : ℝ) := b * N * (p (Q t) / t ^ 2)
  have hV (t) : 0 ≤ V t := by
    have := (hp (Q t)).1
    unfold V
    positivity
  have hk {k : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b) : (k : ℝ) / b ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hb).mpr (by exact_mod_cast hkb)⟩
  have hind (k : ℕ) (hk1 : 1 ≤ k) (hkb : k ≤ b) :
      L (Q (k / b)) ≤ k * K + V (k / b) := by
    induction k, hk1 using Nat.le_induction with
    | base =>
      have hs1 := hs (hk le_rfl hkb)
      norm_num only [Nat.cast_one, one_mul] at hs1 ⊢
      have hcost :=
        (le_add_of_nonneg_left (mul_nonneg hN.le (hp _).1)).trans hs1
      calc
        _ ≤ _ := hl _
        _ ≤ b ^ 2 * (N * (δ ^ 2 * (1 / b) ^ 4)) :=
          mul_le_mul hnb hcost (hf _) (by positivity)
        _ ≤ N * δ ^ 2 := by
          field_simp
          exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hb1)
        _ ≤ _ := by
          unfold K
          linear_combination hV (1 / b) + hE + 2 * N * hδ + 2 * N * sq_nonneg δ
    | succ k hk1 ih =>
      specialize ih (Nat.le_of_succ_le hkb)
      have ht := hk hk1 (Nat.le_of_succ_le hkb)
      have hu := hk (Nat.le.step hk1) hkb
      push_cast at hu ⊢
      set t := (k : ℝ) / b
      set u := ((k : ℝ) + 1) / b
      have htu : u - t = 1 / b := by unfold t u; ring
      have htu' : t ≤ u := sub_nonneg.mp (htu.symm ▸ by positivity)
      have hr : u ≤ 2 * t := by
        have : 1 / (b : ℝ) ≤ t := by unfold t; gcongr; exact_mod_cast hk1
        linarith only [htu, this]
      obtain ⟨hpos, hi⟩ := hstep (Q u) (Q t)
        (sub_le_sub_right (div_le_div_of_nonneg_left hN.le ht.1 htu') _)
      have hm := mesh_step hb (Nat.cast_nonneg _) hnb hN.le hδ ht.1
        htu hr hu.2 (hsp ht) (hsp hu) hpos
      apply hi.trans
      dsimp only [V, K, Q] at ih hm ⊢
      linear_combination ih + hm
  specialize hind b (by exact_mod_cast hb1) le_rfl
  rw [div_self hb.ne'] at hind
  have hp1 := hsp (t := 1) ⟨zero_lt_one, le_rfl⟩
  simp only [V, Q, div_one, sub_self, one_pow, mul_one] at hp1 hind
  calc
    _ ≤ _ := hind
    _ ≤ b * (N * (2 * δ + 4 * δ ^ 2) + E) := by
      unfold K
      linear_combination b * N * hp1
    _ ≤ _ := by gcongr

end PGPath

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
