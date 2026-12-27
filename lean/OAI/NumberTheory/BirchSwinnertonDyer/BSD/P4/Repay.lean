module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

/-- Delay multiple of log p. -/
def dilate (p : Nat.Primes) (c d : ℝ) : ℕ := ⌈(log 4 + |d-c|) / log p⌉₊

/-- Number of layers. -/
def slices (c d s : ℝ) : ℕ := ⌈16 * s / exp (min c d)⌉₊

/-- Repayment exponent. -/
def repay (p : Nat.Primes) (c d s : ℝ) : ℕ := dilate p c d * slices c d s

section

variable (p : Nat.Primes) (c d s : ℝ)

lemma dilate_symm : dilate p c d = dilate p d c := by unfold dilate; rw [abs_sub_comm]
lemma slices_symm : slices c d s = slices d c s := by unfold slices; rw [min_comm]
lemma repay_symm : repay p c d s = repay p d c s := by unfold repay; rw [dilate_symm, slices_symm]

private lemma p_two : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le

private lemma log_p : 0 < log p := log_pos (lt_of_lt_of_le (by norm_num) (p_two p))

private lemma delta_pos : 0 < log 4 + |d-c| :=
  add_pos_of_pos_of_nonneg (log_pos (by norm_num)) (abs_nonneg _)

private lemma exp_mul_log (n : ℕ) : exp (n * log p) = (p : ℝ)^n := by
  rw [exp_nat_mul, exp_log (lt_of_lt_of_le (by norm_num) (p_two p))]

lemma dilate_pos : 0 < dilate p c d := Nat.ceil_pos.mpr (div_pos (delta_pos ..) (log_p p))

lemma le_dilate : log 4 + |d-c| ≤ dilate p c d * log p :=
  (div_le_iff₀ (log_p p)).mp (Nat.le_ceil _)

lemma dilate_lt : dilate p c d * log p < log 4 + |d-c| + log p := by
  have := Nat.ceil_lt_add_one (div_pos (delta_pos c d) (log_p p)).le
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ (log_p p), sub_mul, one_mul,
    sub_lt_iff_lt_add] at this
  exact this

lemma dilate_le (n : ℕ) :
    dilate p c d ≤ n ↔ 4 * exp |d-c| ≤ (p : ℝ)^n := by
  rw [dilate, Nat.ceil_le, div_le_iff₀ (log_p p), ← exp_le_exp, exp_mul_log,
    exp_add, exp_log (by norm_num : (0:ℝ) < 4)]

lemma le_pow_dilate : 4 * exp |d-c| ≤ (p : ℝ) ^ dilate p c d :=
  (dilate_le ..).mp le_rfl

lemma dilate_bound : (dilate p c d : ℝ) ≤ (log 4 + |d-c|) / log 2 + 1 := by
  refine (Nat.ceil_lt_add_one (div_pos (delta_pos ..) (log_p p)).le).le.trans ?_
  exact add_le_add (div_le_div_of_nonneg_left (delta_pos ..).le (log_pos (by norm_num))
    (log_le_log (by norm_num) (p_two p))) le_rfl

@[simp] lemma slices_zero : slices c d 0 = 0 := by simp [slices]
@[simp] lemma repay_zero : repay p c d 0 = 0 := by simp [repay]

lemma slices_pos : 0 < slices c d s ↔ 0 < s := by
  simp [slices, div_pos_iff_of_pos_right (exp_pos _)]

lemma slices_bound (hs : 0 ≤ s) : (slices c d s : ℝ) ≤ 16 * (s / exp (min c d)) + 1 := by
  rw [← mul_div_assoc]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma slice_small : s / (slices c d s : ℝ) ≤ exp (min c d) / 16 := by
  rcases (slices c d s).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, div_zero]
    positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm s, mul_comm (exp _)]
  exact (div_le_iff₀ (exp_pos _)).mp (Nat.le_ceil _)

lemma slices_mono : Monotone (slices c d) := by
  intro a b h
  apply Nat.ceil_mono
  gcongr

lemma repay_mono : Monotone (repay p c d) :=
  fun _ _ h => Nat.mul_le_mul_left _ (slices_mono c d h)

end

variable {α : Type} {u c d s : α → ℝ} {p : α → Nat.Primes}

lemma lin_log_prime (hp : ExpLin u (fun i => (p i : ℝ))) :
    Lin u (fun i => log (p i)) :=
  Lin.of_le' hp fun i => by
    rw [abs_of_pos (log_p _)]
    exact log_le_log (lt_of_lt_of_le (by norm_num) (p_two _))
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

lemma lin_dilate (hc : Lin u c) (hd : Lin u d) (p : α → Nat.Primes) :
    Lin u (fun i => (dilate (p i) (c i) (d i) : ℝ)) :=
  ((((Lin.const _ _).add (hd.sub hc).abs).div_const _).add (Lin.const _ _)).of_le'
    fun i => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact dilate_bound ..

lemma lin_dilate_log (hc : Lin u c) (hd : Lin u d) (hp : ExpLin u (fun i => (p i : ℝ))) :
    Lin u (fun i => dilate (p i) (c i) (d i) * log (p i)) :=
  (((Lin.const _ _).add (hd.sub hc).abs).add (lin_log_prime hp)).of_le'
    fun i => by rw [abs_of_nonneg (mul_nonneg (by positivity) (log_p _).le)]; exact (dilate_lt ..).le

lemma expLin_pow_dilate (hc : Lin u c) (hd : Lin u d) (hp : ExpLin u (fun i => (p i : ℝ))) :
    ExpLin u (fun i => (p i : ℝ)^dilate (p i) (c i) (d i)) :=
  (lin_dilate_log hc hd hp).exp.congr fun _ => exp_mul_log ..

lemma poly_slices (hs : Poly u (fun i => s i / exp (min (c i) (d i)))) :
    Poly u (fun i => (slices (c i) (d i) (s i) : ℝ)) := by
  refine (((Poly.const _ 16).mul hs.abs).add (Poly.const _ 1)).of_le' fun i => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos (exp_pos _)]
  exact (Nat.cast_le.mpr (slices_mono _ _ (le_abs_self _))).trans
    (slices_bound _ _ _ (abs_nonneg _))

lemma poly_repay (hc : Lin u c) (hd : Lin u d)
    (hs : Poly u (fun i => s i / exp (min (c i) (d i)))) (p : α → Nat.Primes) :
    Poly u (fun i => (repay (p i) (c i) (d i) (s i) : ℝ)) :=
  ((lin_dilate hc hd p).poly.mul (poly_slices hs)).congr fun _ => (Nat.cast_mul ..).symm

lemma moderate_pow_repay (hc : Lin u c) (hd : Lin u d)
    (hs : Poly u (fun i => s i / exp (min (c i) (d i)))) (hp : ExpLin u (fun i => (p i : ℝ))) :
    Moderate u (fun i => (p i : ℝ) ^ repay (p i) (c i) (d i) (s i)) :=
  ((poly_repay hc hd hs p).mul (lin_log_prime hp).poly).exp.congr fun _ => exp_mul_log ..

lemma lin_repay (p : Nat.Primes) (c d : ℝ) (hs : Lin u s) :
    Lin u (fun i => (repay p c d (s i) : ℝ)) := by
  have hl : Lin u (fun i => (slices c d (s i) : ℝ)) := by
    refine ((((hs.abs.div_const (exp (min c d))).const_mul 16)).add (Lin.const _ 1)).of_le'
      fun i => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (slices_mono _ _ (le_abs_self _))).trans
      (slices_bound _ _ _ (abs_nonneg _))
  exact (hl.const_mul _).congr fun _ => (Nat.cast_mul ..).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
