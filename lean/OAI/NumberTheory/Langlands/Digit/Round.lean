module

public import OAI.NumberTheory.Langlands.Digit.Period
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Additive approximation of depths (ordinary digit lattices)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open Filter Module
open scoped Topology

lemma exists_roundTemp : ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, (∀ n, f n 1 = 1) ∧
    (∀ h : ℝ, Tendsto (fun n => (f n h : ℝ)) atTop (𝓝 h)) := by
  have li : LinearIndepOn ℚ id {(1 : ℝ)} := (linearIndepOn_singleton_iff ℚ).mpr one_ne_zero
  let b := Basis.extend li
  have approx (x : ℝ) :
      ∃ q : ℕ → ℚ, Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) ∧ (x = 1 → ∀ n, q n = 1) := by
    by_cases h : x = 1
    · subst x
      exact ⟨fun _ => 1, by simp, fun _ _ => rfl⟩
    obtain ⟨q, _, _, hq⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
      Rat.cast_strictMono.monotone x
    exact ⟨q, hq, fun e => (h e).elim⟩
  choose q hq hq1 using approx
  refine ⟨fun n => b.constr ℚ (fun i => q (b i) n), ?_, ?_⟩
  · have : ∃ i, b i = 1 := ⟨⟨1, li.subset_extend _ rfl⟩, Basis.extend_apply_self ..⟩
    obtain ⟨i, hi⟩ := this
    intro n
    refine (congrArg _ hi.symm).trans ((b.constr_basis ℚ (fun i => q (b i) n) i).trans ?_)
    exact hq1 _ hi n
  · intro h
    have : h ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simpa only [b.constr_basis] using hq (b i)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add, Rat.cast_add] using hx.add hy
    | smul a x _ hx =>
      simp only [map_smul]
      simpa only [smul_eq_mul, Rat.cast_mul, Rat.smul_def] using
        hx.const_mul (a : ℝ)

/-- Additive rational approximation of the temperature. -/
def roundTemp : ℕ → ℝ →ₗ[ℚ] ℚ := exists_roundTemp.choose

@[simp] lemma roundTemp_one (n : ℕ) : roundTemp n 1 = 1 := exists_roundTemp.choose_spec.1 n

lemma tendsto_roundTemp (h : ℝ) : Tendsto (fun n => (roundTemp n h : ℝ)) atTop (𝓝 h) :=
  exists_roundTemp.choose_spec.2 h

variable (p : ℕ) [Fact p.Prime]

/-- Positive rational approximation to exp(-u)/log p on the slit. -/
def roundBase (n : ℕ) (u : ℝ) : ℚ :=
  (⌊(n+1) * Real.exp (-u) / logP p⌋ + 1 : ℚ) / (n+1)

/-- Unfolded approximation to exp(-u)/log p. Thus the manuscript's r*
is `roundRadius * logP`. -/
def roundRadius (n : ℕ) : ℝ → ℚ :=
  unfoldFrom p (-logP p) (fun i q => (p : ℚ)^i * q) (roundBase p n)

/-- Rounded shift exponent, in log-p units. -/
def roundDepth (n : ℕ) (h u : ℝ) : ℚ :=
  n * roundTemp n h * roundRadius p n u

lemma roundDepth_add (n : ℕ) (h h' u : ℝ) :
    roundDepth p n (h+h') u = roundDepth p n h u + roundDepth p n h' u := by
  rw [roundDepth, roundDepth, roundDepth, map_add, mul_add, add_mul]

lemma roundRadius_eq {u : ℝ} (hu : u ∈ slit p) (n : ℕ) :
    roundRadius p n u = roundBase p n u :=
  unfoldFrom_of_mem (by rw [neg_add_cancel]; exact hu) (by simp)

lemma roundRadius_sub_zsmul (n : ℕ) (u : ℝ) (i : ℤ) :
    roundRadius p n (u - i • logP p) = (p : ℚ)^i * roundRadius p n u := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact unfoldFrom_sub_zsmul (by intros; rw [zpow_add₀ hp, mul_assoc]) i

lemma roundDepth_sub_zsmul (n : ℕ) (h u : ℝ) (i : ℤ) :
    roundDepth p n h (u - i • logP p) = (p : ℚ)^i * roundDepth p n h u := by
  rw [roundDepth, roundDepth, roundRadius_sub_zsmul, mul_left_comm]

lemma roundRadius_bounds (n : ℕ) (u : ℝ) :
    Real.exp (-u) < roundRadius p n u * logP p ∧
      roundRadius p n u * logP p ≤ Real.exp (-u) * (1 + logP p / (n+1)) := by
  have aux (v : ℝ) (hv : v ∈ slit p) :
      Real.exp (-v) < roundRadius p n v * logP p ∧
        roundRadius p n v * logP p ≤ Real.exp (-v) * (1 + logP p / (n+1)) := by
    rw [roundRadius_eq p hv, roundBase]
    push_cast
    have h := logP_pos p
    have h1 := Int.lt_floor_add_one (((n:ℝ)+1) * Real.exp (-v) / logP p)
    have h2 := Int.floor_le (((n:ℝ)+1) * Real.exp (-v) / logP p)
    rw [div_lt_iff₀ h] at h1
    rw [le_div_iff₀ h] at h2
    have he := mul_le_mul_of_nonneg_right (exp_neg_bounds p hv).1 h.le
    generalize ⌊((n:ℝ)+1) * Real.exp (-v) / logP p⌋ = k at *
    constructor <;> field_simp <;> linarith
  obtain ⟨i, hi⟩ : ∃ i : ℤ, u - i • logP p ∈ slit p := by
    refine ⟨toIocDiv (logP_pos p) (-logP p) u, ?_⟩
    simpa only [slit, neg_add_cancel] using
      sub_toIocDiv_zsmul_mem_Ioc (logP_pos p) (-logP p) u
  have hp : 0 < (p : ℝ)^i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have he : Real.exp (-(u - i • logP p)) = (p : ℝ)^i * Real.exp (-u) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, zsmul_eq_mul, logP, ← Real.log_zpow, Real.exp_log hp]
  specialize aux _ hi
  rw [he, roundRadius_sub_zsmul] at aux
  push_cast at aux
  simpa only [mul_assoc, mul_lt_mul_iff_right₀ hp, mul_le_mul_iff_right₀ hp] using aux

lemma roundRadius_pos (n : ℕ) (u : ℝ) : 0 < roundRadius p n u := by
  have h := (Real.exp_pos _).trans (roundRadius_bounds p n u).1
  exact_mod_cast pos_of_mul_pos_left h (logP_pos p).le

end OAI.NumberTheory.Langlands.Digit
