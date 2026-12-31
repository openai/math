module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Mask
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Scheme.Code
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Clock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Split
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Choice of splitting scale on the clock -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Filter Real
open scoped Topology

variable {I : Type} {l : Ultrafilter I} {n : I → ℕ}

private lemma dyadic_on_clock (hn : Tendsto n l atTop) {A : ℝ} (hA : 1 ≤ A) :
    ∃ a ≥ A, ∃ k : I → ℕ, Tendsto (fun i => (n i : ℝ) / 2 ^ (k i)) l (𝓝 a) := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have he : ∀ᶠ i in (l : Filter I), ∃ k : ℕ,
      (n i : ℝ) / 2 ^ k ∈ Set.Icc A (2 * A) := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
    filter_upwards [ht.eventually (eventually_ge_atTop A)] with i hi
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
      ((one_le_div hA0).mpr (show A ≤ (n i : ℝ) from hi))
      (show (1 : ℝ) < 2 by norm_num)
    rw [le_div_iff₀ hA0] at hk
    rw [div_lt_iff₀ hA0, pow_succ] at hk'
    refine ⟨k, (le_div_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩ <;>
      linarith
  obtain ⟨k, hk⟩ := he.choice
  obtain ⟨a, ha, ht⟩ := (isCompact_Icc (a := A) (b := 2 * A)).ultrafilter_le_nhds
    (l.map (fun i => (n i : ℝ) / 2 ^ (k i))) (le_principal_iff.mpr hk)
  exact ⟨a, ha.1, k, ht⟩

private lemma entropy (hn : Tendsto n l atTop) {a : ℝ} {k : I → ℕ} (ha : 1 ≤ a)
    (hk : Tendsto (fun i => (n i : ℝ) / 2 ^ (k i)) l (𝓝 a)) (t : ℝ) :
    ∀ᶠ i in (l : Filter I),
      (8 * exp (a ^ 2 * t ^ 2 / 2) * cosh (t / 2 ^ (k i)) ^ ((n i) ^ 2))
        ^ (2 ^ (k i)) ≤ exp ((n i) * (a * t ^ 2 + 8)) := by
  let F (x : ℝ) := (log 8 + a ^ 2 * t ^ 2 / 2) / x + x * t ^ 2 / 2
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hc : ContinuousAt F a := by unfold F; fun_prop (disch := positivity)
  have he : F a < a * t ^ 2 + 8 := by
    unfold F
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ ha0]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)]
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    (hc.tendsto.comp hk).eventually (gt_mem_nhds he)] with i hi hb
  have hi0 : (0 : ℝ) < n i := by exact_mod_cast hi
  calc
    _ ≤ (exp (log 8) * exp (a ^ 2 * t ^ 2 / 2) * exp ((t / 2 ^ k i) ^ 2 / 2) ^ ((n i) ^ 2))
        ^ (2 ^ k i) := by
          rw [exp_log (by norm_num)]
          have := cosh_pos (t / 2 ^ k i)
          gcongr
          exact cosh_le_exp_half_sq _
    _ = exp ((n i) * F ((n i : ℝ) / 2 ^ k i)) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_nat_mul]
      congr 1
      unfold F
      push_cast
      field_simp
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb.le hi0.le)

public lemma rankLE_iff {X : Type} [Fintype X] {z : Matrix X X ℚ} {u : ℝ} :
    RankLE z u ↔ (z.rank : ℝ) ≤ Fintype.card X * u := by
  unfold RankLE
  rw [Subsingleton.elim (Fintype.ofFinite X) (inferInstance : Fintype X)]

variable {ι : Type} {d : ι → Type} [Finite ι] [∀ i, Finite (d i)] {g : RatGate d}
  {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

public lemma approx (hn : Tendsto n l atTop)
    (hJ : ∀ᶠ i in (l : Filter I), Nat.card (J i) = (n i) ^ 2)
    (hg : involution g) {A : ℝ} (hA : 1 ≤ A) (t : ℝ) :
    ∃ a ≥ A, ∃ c : (i : I) → Scheme ℚ (J i), ∀ᶠ i in (l : Filter I),
      (c i).weight (cosh t) ≤ exp ((n i) * (a * t ^ 2 + 8)) ∧
      RankLE (powers g - (c i).mat (masked g))
        (exp (-(a ^ 2 * t ^ 2 / 2))) := by
  classical
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (d i)
  obtain ⟨a, ha, k, hk⟩ := dyadic_on_clock hn hA
  have hR : 1 ≤ exp (a ^ 2 * t ^ 2 / 2) := one_le_exp (by positivity)
  choose c hw hr using fun i =>
    uniform_split (masked g) (masked_symmDiff g hg) (masked_empty g)
      t (k i) (Finset.univ (α := J i)) _ hR
  refine ⟨a, ha, c, ?_⟩
  filter_upwards [entropy hn (hA.trans ha) hk t, hJ] with i he hj
  constructor
  · specialize hw i
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hj] at hw
    apply le_of_mul_le_mul_left ((hw.trans he).trans _) (by positivity)
    exact le_mul_of_one_le_left (exp_pos _).le (by linarith only [hR])
  · rw [rankLE_iff, ← masked_univ, exp_neg, ← div_eq_mul_inv,
      le_div_iff₀ (exp_pos _), mul_comm]
    exact hr i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
