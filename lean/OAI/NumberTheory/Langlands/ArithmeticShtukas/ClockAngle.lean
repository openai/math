module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Angles at an auxiliary donor

Arithmetic ingredient of Paper 5, `face:angles`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {p q : ℕ}

private lemma log_ratio_irr (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Irrational (Real.log p / Real.log q) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  rw [irrational_iff_ne_rational]
  intro a b hb h
  have ha : (b.natAbs : ℝ) * Real.log p = (a.natAbs : ℝ) * Real.log q := by
    have hx := (div_eq_div_iff (Real.log_pos hq1).ne' (by exact_mod_cast hb)).mp h
    simpa only [abs_mul, abs_of_pos (Real.log_pos hp1), abs_of_pos (Real.log_pos hq1),
      Nat.cast_natAbs, Int.cast_abs, mul_comm] using congrArg abs hx
  have he : (p : ℝ) ^ b.natAbs = (q : ℝ) ^ a.natAbs := by
    simpa only [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hp1),
      Real.exp_log (zero_lt_one.trans hq1)] using congrArg Real.exp ha
  have he' : p ^ b.natAbs = q ^ a.natAbs := by exact_mod_cast he
  have hd : p ∣ q := hp.dvd_of_dvd_pow
    (he' ▸ (dvd_pow_self p (Int.natAbs_ne_zero.mpr hb)) : p ∣ q ^ a.natAbs)
  exact hne (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one)

open Filter

/-- Arbitrarily large exponents in any class realizing an angle in any open interval. -/
lemma frequently_angle (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {d : ℤ} (hd : 0 < d) (e : ℤ) {a b : ℝ} (hab : a < b) :
    ∃ᶠ k : ℤ in atTop, d ∣ k - e ∧
      ∃ l : ℤ, (k : ℝ) * Real.log p - (l : ℝ) * Real.log q ∈ Set.Ioo a b := by
  rw [frequently_atTop]
  intro K
  let k₀ := e + d * |K - e|
  have hk : K ≤ k₀ := by
    unfold k₀
    have := (le_abs_self (K - e)).trans
      (le_mul_of_one_le_left (abs_nonneg _) (show (1 : ℤ) ≤ d from hd))
    omega
  let s : Set ℝ := Set.Ioo (a - k₀ * Real.log p) (b - k₀ * Real.log p)
  have hs : s.Nonempty := Set.nonempty_Ioo.mpr (sub_lt_sub_right hab _)
  let Q := Real.log q
  let z := (d : ℝ) * Real.log p
  have : Fact (0 < Q) := ⟨Real.log_pos (by exact_mod_cast hq.one_lt)⟩
  let π : ℝ → AddCircle Q := fun x ↦ x
  have op : IsOpenMap π := QuotientAddGroup.isOpenMap_coe
  have dense : DenseRange (fun m : ℕ ↦ m • π z) := by
    apply denseRange_zsmul_iff_nsmul.mp
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    rw [show z / Q = (d : ℝ) * (Real.log p / Q) by unfold z; ring]
    exact (log_ratio_irr hp hq hne).intCast_mul hd.ne'
  obtain ⟨m, y, hy, he⟩ := dense.exists_mem_open (op s isOpen_Ioo) (hs.image _)
  have hx : π (m • z) = π y := (AddCircle.coe_nsmul Q).trans he.symm
  have hmem : (m • z - y) ∈ AddSubgroup.zmultiples Q :=
    QuotientAddGroup.eq_iff_sub_mem.mp hx
  obtain ⟨l, hl⟩ := hmem
  refine ⟨k₀ + d * m, ?_, ?_, l, ?_⟩
  · exact hk.trans (le_add_of_nonneg_right (mul_nonneg hd.le (by simp)))
  · exact ⟨|K - e| + m, by unfold k₀; ring⟩
  · change l • Real.log q = m • ((d : ℝ) * Real.log p) - y at hl
    rw [zsmul_eq_mul, nsmul_eq_mul] at hl
    obtain ⟨lo, hi⟩ := hy
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    constructor <;> linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas
