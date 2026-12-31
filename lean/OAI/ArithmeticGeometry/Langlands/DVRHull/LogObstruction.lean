module

public import OAI.ArithmeticGeometry.Langlands.DVRLog
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import OAI.RingTheory.Langlands.LogBasic
import Mathlib.Tactic.Ring

/-!
# A logarithm is not meromorphic

Suppose the formal `log x` at `x ≡ 1` is a quotient of elements of the
Banach algebra mapping to the DVR. Take `u = 1 - x`, of norm 1, generating
the residue kernel. Multiplication is norm-multiplicative. Since the log
series has unbounded coefficients with sparse dominant terms, reducing
modulo high powers of `u` forces the denominator to vanish as a germ!

This analytic argument for the transcendence of the semistable log
(in combination with an algebraic Kummer argument) will be used for
the injection of BSt into BdR.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.DVRHull

open RingTheory.Langlands

open IsUltrametricDist

variable {p : ℕ} [Fact p.Prime]

private theorem coefficient {m k : ℕ} (hm : m ≠ 0) (hlt : m < p ^ k + p ^ k) (hne : m ≠ p ^ k) :
    ‖(p : ℚ_[p]) ^ k‖ * ‖(m : ℚ_[p])⁻¹‖ ≤ ‖(p : ℚ_[p])‖ := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  have hpr : 1 < (p : ℝ) := by exact_mod_cast hp
  have hv : padicValNat p m < k := by
    by_contra! hh
    obtain ⟨b, hb⟩ := (padicValNat_dvd_iff_le hm).mpr hh
    cases b with
    | zero => simp [hm] at hb
    | succ b =>
      have : b + 1 < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ k)
        (by rwa [← hb, mul_two])
      exact hne (hb.trans (by rw [show b + 1 = 1 by omega, mul_one]))
  rw [norm_pow, Padic.norm_p, norm_inv,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv, inv_pow]
  rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    ← pow_succ]
  exact pow_le_pow_right₀ hpr.le hv

private theorem sum_bound {G : Type} [NormedAddCommGroup G] [IsUltrametricDist G]
    (s : Finset ℕ) (f : ℕ → G) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty, norm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
variable [IsUltrametricDist A] [NormMulClass A] [NormOneClass A]
variable {x : A}

/-- Sparse dominant term estimate. -/
private theorem remainder (hu : ‖1 - x‖ = 1) {k n : ℕ} (hn : n < p ^ k) :
    ‖(p : ℚ_[p]) ^ k • logTrunc x (p ^ k + n) + (1 - x) ^ (p ^ k)‖ ≤ ‖(p : ℚ_[p])‖ := by
  let j := p ^ k - 1
  have hpos : 0 < p ^ k := pow_pos (Fact.out (p := p.Prime)).pos k
  have hj : j + 1 = p ^ k := Nat.sub_add_cancel hpos
  have hj' : j ∈ Finset.range (p ^ k + n) := Finset.mem_range.mpr (by omega)
  have hpn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have e : (p : ℚ_[p]) ^ k • pLogTerm x j = -((1 - x) ^ (p ^ k)) := by
    rw [pLogTerm_eq ℚ_[p], hj, Nat.cast_pow, smul_neg, smul_inv_smul₀ (pow_ne_zero k hpn)]
  rw [logTrunc, ← Finset.sum_erase_add _ _ hj', smul_add, e, neg_add_cancel_right, Finset.smul_sum]
  apply sum_bound _ _ (norm_nonneg _)
  intro i hi
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
  have := Finset.mem_range.mp hmem
  rw [norm_smul, pLogTerm_eq ℚ_[p], norm_neg, norm_smul, norm_pow (1 - x), hu, one_pow, mul_one]
  exact coefficient i.succ_ne_zero (by omega) (by omega)

open Filter Topology

private theorem decay (r : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ k : ℕ in atTop, ‖(p : ℚ_[p])‖ ^ k * r < s := by
  have hp : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out (p := p.Prime)).one_lt)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const r
  rw [zero_mul] at h
  exact h.eventually (gt_mem_nhds hs)

variable {f g : A}

/-- Shrink the uniform bound on representatives of the denominator modulo all powers. -/
private theorem shrink (hu : ‖1 - x‖ = 1)
    (h : ∀ n : ℕ, (1 - x) ^ n ∣ f - g * logTrunc x n)
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ n : ℕ, ∃ a, (1 - x) ^ n ∣ g - a ∧ ‖a‖ ≤ c) (n : ℕ) :
    ∃ a, (1 - x) ^ n ∣ g - a ∧ ‖a‖ ≤ ‖(p : ℚ_[p])‖ * c := by
  have hpp := (Fact.out (p := p.Prime))
  have hp : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hpp.ne_zero)
  obtain ⟨k, hf, hk⟩ := ((decay (p := p) ‖f‖ (mul_pos hp hc)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hpp.one_lt).eventually (eventually_gt_atTop n))).exists
  let m := p ^ k
  let t := (p : ℚ_[p]) ^ k
  let r := t • logTrunc x (m + n) + (1 - x) ^ m
  obtain ⟨a, ha, ha'⟩ := hb (m + n)
  let b := a * r + -(t • f)
  have hb' : ‖b‖ ≤ ‖(p : ℚ_[p])‖ * c := by
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul (remainder hu hk) ha' (norm_nonneg _) hp.le
    · rw [norm_neg, norm_smul, show t = (p : ℚ_[p]) ^ k from rfl, norm_pow]
      exact hf.le
  have e : (1 - x) ^ m * g - b = t • (f - g * logTrunc x (m + n)) + (g - a) * r := by
    dsimp only [b, r]
    simp only [Algebra.smul_def]
    ring
  obtain ⟨z, hz⟩ : (1 - x) ^ (m + n) ∣ (1 - x) ^ m * g - b := by
    rw [e, Algebra.smul_def]
    exact dvd_add (dvd_mul_of_dvd_right (h _) _) (dvd_mul_of_dvd_left ha _)
  rw [pow_add, mul_assoc] at hz
  refine ⟨g - (1 - x) ^ n * z, by rw [sub_sub_cancel]; exact dvd_mul_right _ _, ?_⟩
  have : b = (1 - x) ^ m * (g - (1 - x) ^ n * z) := by rw [mul_sub, ← hz, sub_sub_cancel]
  rwa [this, norm_mul, norm_pow, hu, one_pow, one_mul] at hb'

variable [CompleteSpace A]

include p in
private theorem vanishes (hu : ‖1 - x‖ = 1)
    (h : ∀ n : ℕ, (1 - x) ^ n ∣ f - g * logTrunc x n) (n : ℕ) :
    (1 - x) ^ n ∣ g := by
  have hp : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr (by
    exact_mod_cast (Fact.out (p := p.Prime)).ne_zero)
  have hb (k j : ℕ) :
      ∃ a, (1 - x) ^ j ∣ g - a ∧ ‖a‖ ≤ ‖(p : ℚ_[p])‖ ^ k * (‖g‖ + 1) := by
    induction k generalizing j with
    | zero =>
      rw [pow_zero, one_mul]
      exact ⟨g, by rw [sub_self]; exact dvd_zero _, le_add_of_nonneg_right zero_le_one⟩
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact shrink hu h (mul_pos (pow_pos hp k)
        (add_pos_of_nonneg_of_pos (norm_nonneg g) zero_lt_one)) ih j
  have hi : Isometry (fun a : A => (1 - x) ^ n * a) := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, ← mul_sub, norm_mul, norm_pow, hu, one_pow, one_mul, ← dist_eq_norm]
  suffices g ∈ Set.range (fun a : A => (1 - x) ^ n * a) by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha.symm⟩
  rw [← hi.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := (decay (p := p) (‖g‖ + 1) hε).exists
  obtain ⟨a, ⟨b, hb⟩, ha⟩ := hb k n
  exact ⟨g - a, ⟨b, hb.symm⟩, by rw [dist_eq_norm, sub_sub_cancel]; exact ha.trans_lt hk⟩

variable {k : Type} [Field k] [Algebra ℚ_[p] k] {θ : A →ₐ[ℚ_[p]] k} {t : A}

/-- A relation with the log forces the denominator to have zero germ. -/
public theorem log_obstruction (H : DVRHull θ t)
    (hu : ‖1 - x‖ = 1) (ht : 1 - x ∣ t) (hx : θ x = 1)
    (h : H.ι f = H.ι g * H.dvr.log (H.ι x)) : H.ι g = 0 := by
  have hx' : H.res (H.ι x) = 1 := by rw [H.res_ι, hx]
  have hd (n : ℕ) : (1 - x) ^ n ∣ f - g * logTrunc x n := by
    apply (pow_dvd_pow_of_dvd ht n).trans
    rw [← H.pow_dvd_ι, map_sub, h, map_mul, map_logTrunc ℚ_[p], ← mul_sub]
    exact dvd_mul_of_dvd_right (H.dvr.log_mod hx' n) _
  have htu : t ∣ 1 - x := by rw [← H.base.eq_zero_iff, map_sub, map_one, hx, sub_self]
  refine H.dvr.sep fun n => (H.pow_dvd_ι _ _).mpr ?_
  exact (pow_dvd_pow_of_dvd htu n).trans (vanishes (p := p) hu hd n)

end OAI.ArithmeticGeometry.Langlands.DVRHull
