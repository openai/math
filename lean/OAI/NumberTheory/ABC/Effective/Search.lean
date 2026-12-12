module

public import OAI.NumberTheory.ABC.Effective.Statement
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import OAI.NumberTheory.ABC.Effective.OptimalMultiplier
import OAI.NumberTheory.ABC.Rational.ProbesGrouping

/-!
# Finding the optimal multiplier and all maximizing triples

Ceiling division gives the Witt length exactly. Raising the ratios to
the denominator of the exponent allows integer comparisons that preserve
ties. The strict inequality beyond the cutoff ensures that the search
finds all maximizers.
-/

public section

namespace OAI.NumberTheory.ABC.Effective

variable {p q : ℕ} {t : RawTriple}

/-! ## Inputs and threshold -/

theorem rat_pos_num_den (δ : ℚ) (hδ : 0 < δ) :
    0 < δ.num.natAbs ∧ 0 < δ.den ∧ (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den := by
  have h := Rat.num_pos.mpr hδ
  refine ⟨Int.natAbs_pos.mpr h.ne', δ.den_pos, ?_⟩
  rw [Rat.cast_def, ← Int.cast_natCast δ.num.natAbs, Int.natAbs_of_nonneg h.le]

private lemma ceil_div_eq (n : ℕ) (hp : 0 < p) :
    ⌈(n : ℝ) / p⌉₊ = (n + p - 1) / p := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀' (by positivity), ← Nat.cast_mul, Nat.cast_le,
    ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hp]

/-- Threshold computed exactly. Indeed, for δ = p/q, we have
64000/η = 64000 (q + 2p)/p. -/
theorem threshold_eq (hp : 0 < p) (hq : 0 < q) :
    threshold p q = cutoff ((p : ℝ) / q) := by
  have h : 64000 / eta ((p : ℝ) / q) = ((64000 * (q + 2 * p) : ℕ) : ℝ) / p := by
    unfold eta
    push_cast
    field_simp
  simp only [cutoff, heightThreshold, digitCount, wittLength, h, ceil_div_eq _ hp, threshold]

/-! ## Exact comparison -/

private lemma den_pos (p q : ℕ) (t : RawTriple) : 0 < (powerCode p q t).2 :=
  pow_pos (ABC.Rational.Probes.radical_pos _) _

lemma pow_ratio (p : ℕ) (hq : 0 < q) (t : RawTriple) :
    ratio ((p : ℝ) / q) t ^ q =
      ((powerCode p q t).1 : ℝ) / (powerCode p q t).2 := by
  have h : (1 + (p : ℝ) / q) * q = ((p + q : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    field_simp
    ring
  simp only [ratio, powerCode, div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    h, Real.rpow_natCast, Nat.cast_pow]

private lemma ratio_nonneg (δ : ℝ) (t : RawTriple) : 0 ≤ ratio δ t :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Exact comparison using q-th powers (in particular, ties are detectable). -/
theorem compareLE_iff (p : ℕ) (hq : 0 < q) (t u : RawTriple) :
    compareLE p q t u = true ↔ ratio ((p : ℝ) / q) t ≤ ratio ((p : ℝ) / q) u := by
  have hden (v : RawTriple) : 0 < ((powerCode p q v).2 : ℝ) :=
    Nat.cast_pos.mpr (den_pos p q v)
  rw [← pow_le_pow_iff_left₀ (ratio_nonneg _ _) (ratio_nonneg _ _) hq.ne',
    pow_ratio _ hq, pow_ratio _ hq, div_le_div_iff₀ (hden _) (hden _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact decide_eq_true_iff

/-! ## All maximizers -/

private lemma mem_winners_cut (hp : 0 < p) (hq : 0 < q) :
    t ∈ winners p q ↔
      t ∈ cut ((p : ℝ) / q) ∧ ratio ((p : ℝ) / q) t = optimum ((p : ℝ) / q) := by
  simp only [winners, threshold_eq hp hq, List.mem_filter, List.all_eq_true,
    mem_candidates_cutoff, compareLE_iff _ hq]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, e⟩ := (isGreatest_optimum ((p : ℝ) / q)).1
    refine ⟨ht, (ratio_le_optimum ht).antisymm ?_⟩
    rw [← e]
    exact h u hu
  · rintro ⟨ht, e⟩
    exact ⟨ht, fun _ hu => (ratio_le_optimum hu).trans_eq e.symm⟩

lemma winners_ne_nil (hp : 0 < p) (hq : 0 < q) : winners p q ≠ [] := by
  obtain ⟨t, ht, e⟩ := (isGreatest_optimum ((p : ℝ) / q)).1
  exact List.ne_nil_of_mem ((mem_winners_cut hp hq).mpr ⟨ht, e⟩)

/-- The logarithmic bound ensures that the search captures every triple attaining the optimum. -/
theorem mem_winners_global (hB : LogRadicalBound) (hp : 0 < p) (hq : 0 < q) :
    t ∈ winners p q ↔
      Admissible t ∧ ratio ((p : ℝ) / q) t = optimum ((p : ℝ) / q) := by
  rw [mem_winners_cut hp hq]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨ht, e⟩
    refine ⟨⟨ht, lt_of_not_ge ?_⟩, e⟩
    exact fun h => (ratio_lt_optimum hB (by positivity) ht h).ne e

/-! ## Decoding -/

/-- Dyadic decoding by an integer nth root of a floor. -/
theorem dyadic_eq (hq : 0 < q) (v : ℕ × ℕ) (hv : 0 < v.2)
    {x : ℝ} (hx : 0 ≤ x) (e : x ^ q = (v.1 : ℝ) / v.2) (n : ℕ) :
    dyadic q v n = ⌊x * 2 ^ n⌋₊ := by
  refine eq_of_forall_le_iff fun k => ?_
  have h : 0 ≤ x * 2 ^ n := by positivity
  rw [dyadic, Nat.le_nthRoot_iff hq.ne', Nat.le_div_iff_mul_le hv, Nat.le_floor_iff h,
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h hq.ne', mul_pow, e,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_cast

/-- `maximumPower` exactly represents the optimum. -/
theorem maximumPower_spec (hp : 0 < p) (hq : 0 < q) :
    let δ := (p : ℝ) / q
    let v := maximumPower p q
    0 < v.2 ∧
    optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
    optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
    ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊ := by
  intro δ v
  let t := (winners p q).headD (1, 1, 2)
  have ht : t ∈ winners p q := by
    dsimp only [t]
    rw [List.headD_eq_head?_getD, List.head?_eq_some_head (winners_ne_nil hp hq)]
    exact List.head_mem _
  have hv : 0 < v.2 := den_pos p q t
  have e : optimum δ ^ q = (v.1 : ℝ) / v.2 := by
    rw [← ((mem_winners_cut hp hq).mp ht).2]
    exact pow_ratio p hq t
  refine ⟨hv, e, ?_, dyadic_eq hq v hv (optimum_pos _).le e⟩
  rw [← e, Real.pow_rpow_inv_natCast (optimum_pos _).le hq.ne']

end OAI.NumberTheory.ABC.Effective
