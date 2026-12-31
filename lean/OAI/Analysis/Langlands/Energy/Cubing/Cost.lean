module

public import OAI.Analysis.Langlands.Energy.Cubing.Shift
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Pi.Interval

/-!
# Counting cube bins and setting depth schedules
-/

public section

namespace OAI.Analysis.Langlands.Energy.Cubing

open Set

variable {ι α : Type*} [Fintype ι] {f : α → ι → ℝ}

lemma bin_finite {b : ℝ} (hf : ∀ a i, |f a i| ≤ b) (s) (n) :
    (range (bin s n ∘ f)).Finite := by
  classical
  apply (finite_Icc (bin s n (fun _ : ι ↦ -b)) (bin s n fun _ ↦ b)).subset
  rintro _ ⟨a, rfl⟩
  constructor <;> intro i <;> apply Int.floor_mono <;> gcongr
  · exact (abs_le.mp (hf a i)).1
  · exact (abs_le.mp (hf a i)).2

lemma bin_count (hf : ∀ a i, |f a i| ≤ 1) {s} (hs : s ∈ Icc 0 1) {n}
    [Fintype (range (bin s n ∘ f))] :
    (Fintype.card (range (bin s n ∘ f)) : ℝ) ≤ (9 * 2 ^ n) ^ Fintype.card ι := by
  classical
  have h (x : range (bin s n ∘ f)) (i : ι) : x.1 i ∈ keys n := by
    obtain ⟨_, a, rfl⟩ := x
    exact (keys_bin hs n (f a) i ((hf _ _).trans (by norm_num))).1
  have hc := Fintype.card_le_of_injective (fun x i => (⟨_, h x i⟩ : keys n))
    fun _ _ e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  rw [Fintype.card_fun, Fintype.card_coe] at hc
  exact_mod_cast hc.trans (Nat.pow_le_pow_left (keys_card _) _)

omit [Fintype ι] in
lemma measurable_bin (s : ℝ) (n : ℕ) : Measurable (bin (ι := ι) s n) := by
  unfold bin
  fun_prop

lemma grow {A : ℝ} (hA : 1 ≤ A) (d k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ,
      2 * (A * 4 ^ (d+n)) ≤ B ^ (n+1) ∧
      4 * (9 * 2^(d+n)) ^ k ≤ B ^ (n+1) := by
  let X := max 4 (2 * (A * 4 ^ d))
  let Y : ℝ := max (2 ^ k) (4 * (9 * 2^d)^k)
  have hA' : 0 ≤ A := by linarith
  refine ⟨max X Y, le_max_of_le_left (le_max_of_le_left (by norm_num)), fun n => ?_⟩
  rw [pow_succ']
  constructor
  · rw [pow_add, ← mul_assoc A, ← mul_assoc]
    gcongr
    · exact le_max_of_le_left (le_max_right ..)
    · exact le_max_of_le_left (le_max_left ..)
  · rw [pow_add, ← mul_assoc 9, mul_pow _ (2^n), ← mul_assoc, pow_right_comm _ n]
    gcongr
    · exact le_max_of_le_right (le_max_right ..)
    · exact le_max_of_le_right (le_max_left ..)

open Real

/-- Step to a scale with at most exponential costs. -/
lemma step {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∃ n : ℕ,
      (2 ^ n)⁻¹ ≤ exp (-b) ∧ exp (-C*b) < (2 ^ n)⁻¹ ∧ A^(n+1) ≤ exp (C*b) := by
  have h₂ : 0 < Real.log 2 := log_pos (by norm_num)
  have ha := log_nonneg hA
  let D := 2 + (Real.log 2)⁻¹
  obtain ⟨C,hC,hc,hd⟩ : ∃ C, 1 ≤ C ∧ D * Real.log 2 ≤ C ∧ D * Real.log A ≤ C :=
    ⟨max 1 (max ..), le_max_left .., le_max_of_le_right (le_max_left ..),
     le_max_of_le_right (le_max_right ..)⟩
  refine ⟨C, hC, fun b hb => ?_⟩
  have hb' : 0 ≤ b := by linarith
  let n := ⌈b / Real.log 2⌉₊
  have hl : b ≤ n * Real.log 2 := (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  have hu : (n:ℝ) + 1 ≤ D * b := by
    have hh : (n:ℝ) < b / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_eq_mul_inv] at hh
    unfold D
    linarith
  refine ⟨n, ?_⟩
  have he : (2^n:ℝ)⁻¹ = exp (-(n * Real.log 2)) := by
    rw [exp_neg, exp_nat_mul, exp_log (by norm_num)]
  rw [he]
  refine ⟨by gcongr, ?_, ?_⟩
  · rw [exp_lt_exp]
    linarith [mul_le_mul_of_nonneg_right hc hb', mul_le_mul_of_nonneg_right hu h₂.le]
  · have hh : A ^ (n+1) = exp (((n:ℝ)+1)*Real.log A) := by
      rw [← Nat.cast_add_one, exp_nat_mul, exp_log (by linarith)]
    rw [hh, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hd hb', mul_le_mul_of_nonneg_right hu ha]

/-- Two depth schedule: trim at the finer level. -/
lemma double_step {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∃ n m : ℕ, n ≤ m ∧
      (2 ^ n)⁻¹ ≤ exp (-b) ∧ exp (-C*b) < (2 ^ m)⁻¹ ∧
      A^(n+1) * (2 ^ m)⁻¹ ≤ exp (-2*b) ∧ A^(m+1) ≤ exp (C*b) := by
  obtain ⟨C, hc, h⟩ := step hA
  have hc' : 1 ≤ C+2 := by linarith
  refine ⟨C*(C+2), one_le_mul_of_one_le_of_one_le hc hc', fun b hb => ?_⟩
  obtain ⟨n, hu, hl, hk⟩ := h b hb
  obtain ⟨m, hu', hl', hk'⟩ := h _ (one_le_mul_of_one_le_of_one_le hc' hb)
  rw [← mul_assoc] at hk'
  rw [← mul_assoc, neg_mul] at hl'
  refine ⟨n, m, ?_, hu, hl', ?_, hk'⟩
  · by_contra! hgt
    refine (hl.trans_le (show _ ≤ (2^m:ℝ)⁻¹ by gcongr; norm_num)).not_ge ?_
    exact hu'.trans (exp_le_exp.mpr (by linarith))
  · exact (mul_le_mul hk hu' (by positivity) (by positivity)).trans_eq (by rw [← exp_add]; ring_nf)

end OAI.Analysis.Langlands.Energy.Cubing
