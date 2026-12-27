module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Logarithm on units

`ulog p x` in a Banach ℚ_p-algebra is the p-adic logarithm, on the
multiplicative group `IsLogUnit` of "loggable" elements: some positive
power close to 1 (equivalently: factorial powers tend to 1).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common
open Filter Topology

variable (p : Nat.Primes)
  {R : Type*} [CommRing R] [TopologicalSpace R] [Algebra ℚ_[p] R]

@[expose] def ulogDiff (x : R) (m : ℕ) : R := (m : ℚ_[p])⁻¹ • (x^m - 1)

def ulog (x : R) : R :=
  limUnder atTop fun n : ℕ => ulogDiff p x n.factorial

lemma ulog_eq_of_tendsto [T2Space R] (x y : R)
    (h : Tendsto (fun n : ℕ => ulogDiff p x n.factorial) atTop (𝓝 y)) :
    ulog p x = y := h.limUnder_eq

omit [TopologicalSpace R] in
lemma ulogDiff_div (x : R) (m n : ℕ) :
    ulogDiff p x (m*n) = (m : ℚ_[p])⁻¹ • ulogDiff p (x^m) n := by
  simp [ulogDiff, pow_mul, mul_smul, mul_comm]

end BSD.Common

namespace BSD.Common
open Filter Topology


variable {p : Nat.Primes}
private lemma nat_small (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (n : ℤ)

private lemma factorial_tendsto :
    Tendsto (fun n : ℕ => (n.factorial : ℚ_[p])) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε h => ?_)
  have hl : ‖(p.val : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one h hl
  filter_upwards [eventually_ge_atTop (p.val^k)] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (pow_pos p.2.pos k) hn
  rw [hm, dist_zero_right, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (nat_small m)).trans_lt hk

lemma norm_natCast_padic_inv_le (n : ℕ) :
    ‖(n : ℚ_[p])⁻¹‖ ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (pow_padicValNat_dvd (p := p) (n := n))

private lemma choose_coeff (m k : ℕ) :
    (m.choose (k+1) : ℚ_[p]) = m * (((m-1).choose k : ℚ_[p]) / (k+1)) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, ← mul_div_assoc, eq_div_iff]
    · exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
    · exact_mod_cast Nat.succ_ne_zero k

private lemma choose_tendsto {α : Type*} {l : Filter α} {f : α → ℕ}
    (nf : ∀ᶠ a in l, f a ≠ 0) (hf : Tendsto (fun a => (f a : ℚ_[p])) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun a => ((f a - 1).choose k : ℚ_[p])) l (𝓝 ((-1)^k)) := by
  induction k with
  | zero => simpa using (tendsto_const_nhds (x := (1 : ℚ_[p])) (f := l))
  | succ k ih =>

    have h := (hf.mul (ih.div_const (k+1))).sub ih
    rw [zero_mul, zero_sub] at h
    rw [pow_succ, mul_neg_one]
    apply h.congr'
    filter_upwards [nf] with a ha
    rw [← choose_coeff, sub_eq_iff_eq_add, ← Nat.cast_add]
    congr 1
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero ha
    rw [en, Nat.succ_sub_one, Nat.choose, add_comm]

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]

private lemma term_bound (x : R) (k : ℕ) (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) :
    ‖(a / (k+1)) • x^(k+1)‖ ≤ (k+1 : ℝ) * ‖x‖^(k+1) := by
  rw [norm_smul, div_eq_mul_inv, norm_mul]
  refine mul_le_mul ?_ (norm_pow_le' x (Nat.succ_pos k)) (norm_nonneg _) (by positivity)
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
  simpa using norm_natCast_padic_inv_le (p := p) (k+1)

private lemma ulogDiff_sum (p : Nat.Primes) {R : Type*} [NormedCommRing R]
    [NormedAlgebra ℚ_[p] R] (x : R) (m : ℕ) (hm : m ≠ 0) :
    ulogDiff p x m = ∑' k : ℕ, (((m-1).choose k : ℚ_[p]) / (k+1)) • (x-1)^(k+1) := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · conv_lhs => rw [ulogDiff, ← sub_add_cancel x 1, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk

    rw [mul_comm _ (m.choose (k+1) : R), ← map_natCast (algebraMap ℚ_[p] R), ← Algebra.smul_def,
      choose_coeff, smul_smul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div, zero_smul]

private lemma summable_bound {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    Summable (fun k : ℕ => (k+1 : ℝ) * r^(k+1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hr.1]; exact hr.2)
  simpa using (summable_nat_add_iff 1).mpr h

variable [CompleteSpace R]

private lemma principal {x : R} (hx : ‖x-1‖ < 1)
    {α : Type*} {l : Filter α} {f : α → ℕ}
    (nf : ∀ᶠ a in l, f a ≠ 0) (hf : Tendsto (fun a => (f a : ℚ_[p])) l (𝓝 0)) :
    Tendsto (fun a => ulogDiff p x (f a)) l
      (𝓝 (∑' k : ℕ, (((-1)^k : ℚ_[p]) / (k+1)) • (x-1)^(k+1))) := by
  refine (tendsto_tsum_of_dominated_convergence (summable_bound ⟨norm_nonneg _, hx⟩)
    (fun k => ((choose_tendsto nf hf k).div_const _).smul tendsto_const_nhds)
    (Eventually.of_forall fun n k => term_bound _ _ _ (nat_small _))).congr' ?_
  filter_upwards [nf] with a ha using (ulogDiff_sum p x (f a) ha).symm

variable (p) in
lemma hasSum_ulog {x : R} (hx : ‖x-1‖ < 1) :
    HasSum (fun k : ℕ => (((-1)^k : ℚ_[p]) / (k+1)) • (x-1)^(k+1)) (ulog p x) := by
  rw [ulog_eq_of_tendsto p x _ (principal hx
    (Eventually.of_forall Nat.factorial_ne_zero) factorial_tendsto)]
  exact ((summable_bound ⟨norm_nonneg _, hx⟩).of_norm_bounded
    (fun k => term_bound _ _ _ (by simp))).hasSum

lemma ulogDiff_tendsto {x : R} (hx : ‖x-1‖ < 1)
    {α : Type*} {l : Filter α} {f : α → ℕ}
    (nf : ∀ᶠ a in l, f a ≠ 0) (hf : Tendsto (fun a => (f a : ℚ_[p])) l (𝓝 0)) :
    Tendsto (fun a => ulogDiff p x (f a)) l (𝓝 (ulog p x)) := by
  simpa only [(hasSum_ulog p hx).tsum_eq] using principal hx nf hf

end BSD.Common

namespace BSD.Common
open Filter Topology

variable {R : Type*} [NormedCommRing R]

/-- Some positive power is close to 1. -/
@[expose] def IsLogUnit (x : R) := ∃ m : ℕ, m ≠ 0 ∧ ‖x^m-1‖ < 1

lemma isLogUnit_of_near {x : R} (h : ‖x-1‖ < 1) : IsLogUnit x :=
  ⟨1, one_ne_zero, by rwa [pow_one]⟩

variable (p : Nat.Primes) [NormedAlgebra ℚ_[p] R] [CompleteSpace R]

lemma IsLogUnit.ulog_tendsto {x : R} (hx : IsLogUnit x) :
    Tendsto (fun n : ℕ => ulogDiff p x n.factorial) atTop (𝓝 (ulog p x)) := by
  obtain ⟨m, hm, hx⟩ := hx
  let f := fun n : ℕ => n.factorial / m
  have hf : ∀ᶠ n in atTop, m * f n = n.factorial := by
    filter_upwards [eventually_ge_atTop m] with n hn
    exact Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.pos_of_ne_zero hm) hn)
  have hfn : ∀ᶠ n in atTop, f n ≠ 0 := by
    filter_upwards [hf] with n hn
    exact right_ne_zero_of_mul (hn.symm ▸ n.factorial_ne_zero)
  have hft : Tendsto (fun n => (f n : ℚ_[p])) atTop (𝓝 0) := by
    rw [← mul_zero (m : ℚ_[p])⁻¹]
    refine (factorial_tendsto.const_mul _).congr' ?_
    filter_upwards [hf] with n hn
    rw [← hn, Nat.cast_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]
  have h : Tendsto (fun n : ℕ => ulogDiff p x n.factorial) atTop
      (𝓝 ((m : ℚ_[p])⁻¹ • ulog p (x^m))) := by
    refine ((ulogDiff_tendsto hx hfn hft).const_smul _).congr' ?_
    filter_upwards [hf] with n hn
    rw [← hn, ulogDiff_div]
  rwa [ulog_eq_of_tendsto p x _ h]

include p in
lemma IsLogUnit.factorial {x : R} (hx : IsLogUnit x) :
    Tendsto (fun n : ℕ => x ^ n.factorial) atTop (𝓝 1) := by
  have h := ((factorial_tendsto (p := p)).smul (hx.ulog_tendsto p)).add_const 1
  simpa [ulogDiff, smul_smul, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)] using h

lemma ulog_mul {x y : R} (hx : IsLogUnit x) (hy : IsLogUnit y) :
    ulog p (x*y) = ulog p x + ulog p y := by
  apply ulog_eq_of_tendsto
  rw [← one_mul (ulog p y)]
  refine ((hx.ulog_tendsto p).add ((hx.factorial p).mul (hy.ulog_tendsto p))).congr ?_
  intro n
  rw [ulogDiff, ulogDiff, mul_smul_comm, ← smul_add, ulogDiff, mul_pow, mul_sub, mul_one,
    add_comm (_ - 1), sub_add_sub_cancel]

omit [CompleteSpace R] in
lemma ulog_one : ulog p (1 : R) = 0 := by
  refine ulog_eq_of_tendsto p _ _ (tendsto_const_nhds.congr (fun n => ?_))
  simp [ulogDiff]

end BSD.Common

namespace BSD.Common
open Filter Topology

variable {R : Type*} [NormedCommRing R]

lemma IsLogUnit.isUnit [CompleteSpace R] {x : R} (hx : IsLogUnit x) : IsUnit x := by
  obtain ⟨m, hm, hx⟩ := hx
  rw [norm_sub_rev] at hx
  have := isUnit_one_sub_of_norm_lt_one hx
  rw [sub_sub_cancel] at this
  exact (isUnit_pow_iff hm).mp this


lemma isLogUnit_one : IsLogUnit (1 : R) :=
  isLogUnit_of_near (by simp)

lemma isLogUnit_of_tendsto {x : R}
    (hx : Tendsto (fun n : ℕ => x ^ n.factorial) atTop (𝓝 1)) : IsLogUnit x := by
  have h := hx.sub_const 1
  rw [sub_self] at h
  obtain ⟨n,hn⟩ := (h.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists
  exact ⟨n.factorial,n.factorial_ne_zero, by simpa [Metric.mem_ball] using hn⟩

variable [IsUltrametricDist R]
variable {x y : R}

private lemma near_mul (hx : ‖x-1‖ < 1) (hy : ‖y-1‖ < 1) : ‖x*y-1‖ < 1 := by
  rw [show x*y-1 = (x-1)*(y-1) + ((x-1)+(y-1)) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
    ((norm_mul_le ..).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hy.le).trans_lt hx))
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)))

private lemma near_pow (hx : ‖x-1‖ < 1) (n : ℕ) : ‖x^n-1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact near_mul ih hx

lemma IsLogUnit.mul (hx : IsLogUnit x) (hy : IsLogUnit y) : IsLogUnit (x*y) := by
  obtain ⟨m,hm,hx⟩ := hx
  obtain ⟨n,hn,hy⟩ := hy
  refine ⟨m*n, mul_ne_zero hm hn, ?_⟩
  rw [mul_pow, pow_mul, mul_comm m n, pow_mul]
  exact near_mul (near_pow hx _) (near_pow hy _)

lemma IsLogUnit.pow (hx : IsLogUnit x) (n : ℕ) : IsLogUnit (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact isLogUnit_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma IsLogUnit.inv (hx : IsLogUnit x) (h : x*y=1) : IsLogUnit y := by
  obtain ⟨m,hm,hx⟩ := hx
  refine ⟨m,hm,?_⟩
  by_contra! hn
  have he : y^m-1 = (1 - x^m)*(y^m-1) + (1 - x^m) := by
    rw [mul_sub, mul_one, sub_add_cancel, sub_mul, one_mul, ← mul_pow, h, one_pow]
  rw [norm_sub_rev] at hx
  refine lt_irrefl ‖y^m-1‖ ?_
  conv_lhs => rw [he]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
    ((norm_mul_le ..).trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans_le hn) hx))
    (hx.trans_le hn))


variable (p : Nat.Primes) [NormedAlgebra ℚ_[p] R] [CompleteSpace R]

lemma ulog_pow (hx : IsLogUnit x) (n : ℕ) : ulog p (x^n) = n • ulog p x := by
  induction n with
  | zero => rw [pow_zero, ulog_one, zero_smul]
  | succ n ih => rw [pow_succ, ulog_mul _ (hx.pow n) hx, ih, succ_nsmul]

lemma ulog_inv (hx : IsLogUnit x) (h : x*y=1) : ulog p y = -ulog p x :=
  eq_neg_of_add_eq_zero_right (by rw [← ulog_mul _ hx (hx.inv h), h, ulog_one])

end BSD.Common

namespace BSD.Common
open Filter Topology

variable (p : Nat.Primes) {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [NormedAlgebra ℚ_[p] R] [CompleteSpace R]


lemma norm_ulog_tail {x : R} (hx : ‖x-1‖ < 1) (m : ℕ) {C : ℝ}
    (hC : ∀ k : ℕ, (k+1 : ℝ) * ‖x-1‖^k ≤ C) :
    ‖ulog p x - ∑ k ∈ Finset.range m,
      (((-1)^k : ℚ_[p]) / (k+1)) • (x-1)^(k+1)‖ ≤
    (m+C) * ‖x-1‖^(m+1) := by
  let f := fun k : ℕ => (((-1)^k : ℚ_[p]) / (k+1)) • (x-1)^(k+1)
  have h : HasSum (fun k => f (k+m)) (ulog p x - ∑ k ∈ Finset.range m, f k) :=
    (hasSum_nat_add_iff m).mpr (by rw [sub_add_cancel]; exact hasSum_ulog p hx)
  change ‖_ - ∑ k ∈ Finset.range m, f k‖ ≤ _
  rw [← h.tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro k
  refine (term_bound (x-1) (k+m) _ (by simp)).trans ?_
  rw [add_assoc k m, pow_add, ← mul_assoc, Nat.cast_add, add_comm (k : ℝ),
    add_assoc, add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_right
    (by positivity) (pow_le_one₀ (norm_nonneg _) hx.le)) (hC k)) (by positivity)


lemma ulog_tail_bound {x : R} (hx : ‖x-1‖ < 1) (m : ℕ) :
    ‖ulog p x - ∑ k ∈ Finset.range m,
      (((-1)^k : ℚ_[p]) / (k+1)) • (x-1)^(k+1)‖ ≤
    (m+(1-‖x-1‖)⁻¹) * ‖x-1‖^(m+1) := by
  apply norm_ulog_tail p hx
  intro k
  have h := Finset.sum_le_sum (s := Finset.range (k+1)) (fun i hi =>
    pow_le_pow_of_le_one (norm_nonneg _) hx.le
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  refine h.trans ?_
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hx), geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

private lemma half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (k : ℕ) :
    (k+1 : ℝ) * r^k ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right (show (k+1 : ℝ) ≤ 2^k by
    exact_mod_cast Nat.lt_two_pow_self) (by positivity)) ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (by linarith)

lemma ulog_error {x : R} (hx : ‖x-1‖ ≤ 1/2) :
    ‖ulog p x - (x-1)‖ ≤ 2 * ‖x-1‖^2 := by
  have := norm_ulog_tail p (x := x) (by linarith) 1 (half (norm_nonneg _) hx)
  simpa [one_add_one_eq_two] using this

lemma ulog_norm {x : R} (hx : ‖x-1‖ < 1/2) : ‖ulog p x‖ = ‖x-1‖ := by
  obtain rfl | hn := eq_or_ne x 1
  · simp [ulog_one]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hl : ‖ulog p x - (x-1)‖ < ‖x-1‖ :=
    (ulog_error p hx.le).trans_lt (by nlinarith)
  simpa [max_eq_right hl.le] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hl.ne

lemma IsLogUnit.continuousAt_ulog {x : R} (hx : IsLogUnit x) :
    ContinuousAt (ulog p) x := by
  obtain ⟨y,hy⟩ := (isUnit_iff_exists_inv).mp hx.isUnit
  have h1 := (continuousAt_id (x := x)).mul (continuousAt_const (y := y))
  have h2 : Tendsto (fun z => ‖z * y - 1‖) (𝓝 x) (𝓝 0) := by
    simpa [ContinuousAt, id_eq, hy] using (h1.sub (continuousAt_const (y := (1 : R)))).norm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (h2.congr' ?_)
  filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with z hz
  have hz' := isLogUnit_of_near (hz.trans (by norm_num))
  rw [← ulog_norm p hz, eq_sub_iff_add_eq.mpr (show ulog p (z*y) + ulog p x = ulog p z by
    rw [← ulog_mul _ hz' hx, mul_assoc, mul_comm y, hy, mul_one])]

end BSD.Common

namespace BSD.Common
open Filter Topology

variable (p : Nat.Primes) {R : Type*} [NormedCommRing R]
  [NormedAlgebra ℚ_[p] R] [CompleteSpace R]
  {S : Type*} [NormedCommRing S] [Algebra ℚ_[p] S]

lemma map_ulog (f : R →ₐ[ℚ_[p]] S) (hf : Continuous f)
    {x : R} (hx : IsLogUnit x) :
    f (ulog p x) = ulog p (f x) := by
  refine (ulog_eq_of_tendsto p (f x) _ ?_).symm
  simpa [Function.comp_def, ulogDiff] using
    (hf.tendsto (ulog p x)).comp (hx.ulog_tendsto p)

lemma isLogUnit_map (f : R →ₐ[ℚ_[p]] S) (hf : Continuous f)
    {x : R} (hx : IsLogUnit x) : IsLogUnit (f x) := by
  apply isLogUnit_of_tendsto
  simpa [Function.comp_def] using (hf.tendsto 1).comp (hx.factorial p)

end BSD.Common

namespace BSD.Common
open Filter Topology

variable {K : Type*} [NormedField K] [ProperSpace K]

lemma isLogUnit_of_norm_one {x : K} (hx : ‖x‖ = 1) : IsLogUnit x := by
  obtain ⟨_, -, f, hf, h⟩ := (isCompact_closedBall (0:K) 1).tendsto_subseq
    (x := fun n => x^n) (fun n => by simp [hx])
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp h.cauchySeq 1 zero_lt_one
  have hd : dist (x^(f (n+1))) (x^(f n)) < 1 := hn _ (Nat.le_succ _) _ le_rfl
  have hlt := hf (Nat.lt_succ_self n)
  obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le hlt.le
  refine ⟨k, by omega, ?_⟩
  rwa [dist_eq_norm, hk', pow_add, ← mul_sub_one, norm_mul, norm_pow, hx, one_pow,
    one_mul] at hd

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
