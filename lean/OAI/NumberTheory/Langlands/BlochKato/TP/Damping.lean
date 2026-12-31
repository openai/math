module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Scale and iteration for the Y independence estimate

A radius $T$ is tested one multiplicative step at a time. After one step
at this radius, the round-down prescription reduces the label radius by a
large factor, and normalized bin threshold detection depends on amplifying
the estimate to full height scale at this $T$. Insert an additional
integer multiplication by $\lfloor M / (aT)\rfloor$.
Here are the numerical estimates and charged iteration.

The depth-deficit estimate reflects quadratic costs of that integer
multiplication. The two input deficits being combined are from:

* passive caps: $O(H ^ e (T / M) ^ 2)$;
* a hypothesized low radius $U$ for an error: $O((U / M) ^ 2)$.

A single constant $C$ in the inequality can absorb all factors,
including those from the fixed polynomial cap formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Damping

/-- At modulus `M`, amplification `a` and input radius `T`, the additional
multiplicity is the integer part of a ratio. -/
def extra (M a T : ℝ) : ℕ :=
  ⌊M / (a * T)⌋₊

theorem extra_bound {M a T : ℝ} (hm : 0 ≤ M) (ha : 0 < a) (ht : 0 < T) :
    (extra M a T : ℝ) ≤ M / (a * T) :=
  Nat.floor_le (div_nonneg hm (mul_pos ha ht).le)

theorem extra_pos {M a T : ℝ} (ha : 0 < a) (ht : 0 < T) (hat : a * T ≤ M) :
    0 < extra M a T :=
  Nat.floor_pos.mpr ((one_le_div (mul_pos ha ht)).mpr hat)

/-- The extra multiplication puts radius `T` near unit scale. -/
theorem extra_scale {M a T : ℝ} (ha : 0 < a) (ht : 0 < T) (hat : a * T ≤ M) :
    let r := (extra M a T : ℝ) * a / M
    0 < r ∧ 1 / 2 ≤ r * T ∧ r * T ≤ 1 := by
  dsimp
  have hm := lt_of_lt_of_le (mul_pos ha ht) hat
  let k : ℝ := extra M a T
  have kp : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ extra M a T from extra_pos ha ht hat)
  have kh : M / (a * T) ≤ k + k :=
    (Nat.lt_floor_add_one (M / (a * T))).le.trans (add_le_add le_rfl kp)
  refine ⟨div_pos (mul_pos (zero_lt_one.trans_le kp) ha) hm, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    change _ ≤ k * a * T
    linarith [(div_le_iff₀ (mul_pos ha ht)).mp kh]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hm, one_mul, mul_assoc]
    exact (le_div_iff₀ (mul_pos ha ht)).mp (extra_bound hm.le ha ht)

theorem damp {C δ : ℝ} (hc : 2 ≤ C) (e : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {M a T U L : ℝ},
      0 < a → 0 < T → 0 < M → 0 ≤ U → 1 ≤ L → B * L ^ e ≤ a → B * U ≤ a * T →
      ∃ H, 2 ≤ H ∧ C * L / H ≤ 1 ∧
        C * (extra M a T : ℝ) ^ 2 * (H ^ e * (T / M) ^ 2 + (U / M) ^ 2) ≤ δ := by
  have cp : 0 < C := by linarith
  let B := max 1 (C * (C ^ e + 1) / δ)
  have b : 1 ≤ B := le_max_left ..
  have bp : 0 < B := zero_lt_one.trans_le b
  refine ⟨B, b, ?_⟩
  intro M a T U L ha ht hm hu hl amp tiny
  have ep : 1 ≤ L ^ e := one_le_pow₀ hl
  have ba : B ≤ a := (le_mul_of_one_le_right bp.le ep).trans amp
  have hH : 2 ≤ C * L := hc.trans (le_mul_of_one_le_right cp.le hl)
  refine ⟨C * L, hH, (div_self (by linarith : C * L ≠ 0)).le, ?_⟩
  have fre : (C * L) ^ e / a ^ 2 ≤ C ^ e / B ^ 2 := by
    rw [mul_pow, div_le_div_iff₀ (sq_pos_of_pos ha) (sq_pos_of_pos bp)]
    calc
      _ = C ^ e * (B * L ^ e * B) := by ring
      _ ≤ C ^ e * (a * a) := by gcongr
      _ = _ := by rw [sq]
  have ratio : U / (a * T) ≤ 1 / B :=
    (div_le_div_iff₀ (mul_pos ha ht) bp).mpr (by rw [one_mul, mul_comm U]; exact tiny)
  calc
    _ ≤ C * (M / (a * T)) ^ 2 * _ := by gcongr; exact extra_bound hm.le ha ht
    _ = C * ((C * L) ^ e / a ^ 2 + (U / (a * T)) ^ 2) := by field_simp
    _ ≤ C * (C ^ e / B ^ 2 + (1 / B) ^ 2) := by gcongr ?_ * (?_ + ?_ ^ 2)
    _ = (C * (C ^ e + 1)) / B ^ 2 := by rw [one_div_pow, ← add_div, mul_div_assoc]
    _ ≤ δ := by
      apply (div_le_iff₀ (sq_pos_of_pos bp)).mpr
      rw [mul_comm δ]
      exact (div_le_iff₀ hδ).mp
        ((le_max_right _ _).trans (show B ≤ B ^ 2 by nlinarith))

/-- Charged geometric iteration down to a target radius. -/
theorem iterate (E : Point) {g c s t : ℝ}
    (hg : 1 < g) (hc : 0 ≤ c) (ht : 0 < t) (hts : t ≤ s)
    (P : ℝ → E.M → Prop)
    (mono : ∀ {a b m}, a ≤ b → P a m → P b m) (initial : ∀ m, P s m)
    (step : ∀ a, t ≤ a → a ≤ s → ∀ m, P a m → E.Force c (fun n => P (a / g) (n * m))) :
    E.Force (c * (1 + Real.log (s / t) / Real.log g)) (P t) := by
  have gp := zero_lt_one.trans hg
  have all (n : ℕ) : E.Force (c * n) (P (max t (s / g ^ n))) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, mul_zero, pow_zero, div_one, max_eq_right hts]
      exact .zero initial
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ, ← div_div]
      apply ih.bind
      intro m pm
      have sm := max_le hts (div_le_self (ht.trans_le hts).le (one_le_pow₀ (n := n) hg.le))
      apply (step _ (le_max_left ..) sm m pm).imp
      intro _ h
      refine mono ?_ h
      rcases le_total t (s / g ^ n) with le|le
      · rw [max_eq_right le]
        exact le_max_right ..
      · rw [max_eq_left le]
        exact (div_le_self ht.le hg.le).trans (le_max_left ..)
  let x := Real.log (s / t) / Real.log g
  let n := ⌈x⌉₊
  have rat := (one_le_div ht).mpr hts
  have dec : s / g ^ n ≤ t := by
    rw [div_le_iff₀ (pow_pos gp n), mul_comm, ← div_le_iff₀ ht,
      ← Real.log_le_log_iff (zero_lt_one.trans_le rat) (pow_pos gp n), Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos hg)).mp (Nat.le_ceil x)
  have q := all n
  rw [max_eq_left dec] at q
  apply q.mono
  rw [add_comm 1]
  have xpos : 0 ≤ x :=
    div_nonneg (Real.log_nonneg rat) (Real.log_nonneg hg.le)
  exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one xpos).le hc

end OAI.NumberTheory.Langlands.BlochKato.TP.Damping
