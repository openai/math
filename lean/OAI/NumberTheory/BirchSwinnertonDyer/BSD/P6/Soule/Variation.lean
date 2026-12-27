module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ULog
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Primitive estimate for the explicit reciprocity law. A multiplicative
finite-difference argument gives `variation`. Let `a,h` be units
with `‖h - 1‖ < p⁻¹`. If the polynomial of degree at most `t` is bounded
in norm by `C` on the points `a h^j` for `j ≥ 0`, its primitive defined
below changes by at most `p^(t+1) ‖h - 1‖ C` from `a` to `a h`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Finset Filter Topology

variable (p : Nat.Primes) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
  [IsUltrametricDist M]

/-- Primitive contribution for coefficient number i. -/
def primFactor (t i : ℕ) (a : ℚ_[p]) : ℚ_[p] :=
  if i = t then -(t : ℚ_[p]) * ulog p a
  else -(t : ℚ_[p]) / (i - (t : ℚ_[p])) * a ^ ((i:ℤ) - t)

/-- Primitive of -t a^(-t-1) F(a). -/
def primitive (t : ℕ) (F : ℕ → M) (a : ℚ_[p]) : M :=
  ∑ i ∈ range (t+1), primFactor p t i a • F i

lemma primFactor_eq (t i : ℕ) (a : ℚ_[p]) :
    primFactor p t i a = if i = t then -(t : ℚ_[p]) * ulog p a
      else -(t : ℚ_[p]) / (i - (t : ℚ_[p])) * a ^ ((i:ℤ) - t) := by rfl

omit [IsUltrametricDist M] in
lemma primitive_eq (t : ℕ) (F : ℕ → M) (a : ℚ_[p]) :
    primitive p t F a = ∑ i ∈ range (t+1), primFactor p t i a • F i := by rfl

open IsUltrametricDist

section Ultra

variable {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G] {x y : G} {C : ℝ}

lemma bound_add (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) : ‖x+y‖ ≤ C :=
  (norm_add_le_max ..).trans (max_le hx hy)

lemma bound_sub (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) : ‖x-y‖ ≤ C :=
  sub_eq_add_neg x y ▸ bound_add hx (by rw [norm_neg]; exact hy)

lemma bound_sum {ι : Type*} (hC : 0 ≤ C) {s : Finset ι} {f : ι → G}
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact bound_add (h a (mem_insert_self ..))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma stable (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← sub_add_cancel x y, norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

end Ultra

variable {p}

lemma zpow_dist {x : ℚ_[p]} (hx : ‖x‖ = 1) (i : ℤ) :
    ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by
  have d (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x-1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← sub_add_sub_cancel _ x, ← sub_one_mul]
      exact bound_add (by rwa [norm_mul, hx, mul_one]) le_rfl
  cases i with
  | ofNat n => simpa using d n
  | negSucc n =>
    have : x ^ (n+1) ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
    rw [zpow_negSucc, ← one_div, div_sub_one this, norm_div, norm_pow, hx, one_pow, div_one,
      norm_sub_rev]
    exact d _

/-! ## A recurrence estimate -/

private def H (k : ℕ) (x : ℚ_[p]) : ℚ_[p] :=
  ∑ j ∈ range p.val, x ^ (p.val ^ k * j)

private lemma norm_H {x : ℚ_[p]} (hx : ‖x‖ = 1) (hn : ‖x-1‖ < (p.val : ℝ)⁻¹) (k : ℕ) :
    ‖H k x‖ = (p.val : ℝ)⁻¹ := by
  rw [← Padic.norm_p]
  apply stable
  rw [Padic.norm_p, show (p.val : ℚ_[p]) = ∑ _ ∈ range p.val, (1 : ℚ_[p]) by simp,
    H, ← sum_sub_distrib]
  exact lt_of_le_of_lt (bound_sum (norm_nonneg (x-1)) (fun j _ =>
    by simpa only [zpow_natCast] using zpow_dist hx (↑(p.val ^ k * j : ℕ)))) hn

private lemma transfer (y : ℕ → M) (C : ℝ) (c : ℕ → ℚ_[p])
    (hc : ∀ k, ‖c k‖ = (p.val : ℝ)⁻¹)
    (hrec : ∀ k, ‖(p.val : ℚ_[p]) • y (k+1) - c k • y k‖ ≤ C)
    (lim : M) (hl : Tendsto y atTop (𝓝 lim)) (bound : ‖lim‖ ≤ p.val * C)
    (k : ℕ) :
    ‖y k‖ ≤ p.val * C := by
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  by_contra! h
  obtain ⟨n,lt,hn⟩ := ((hl.norm.eventually_lt_const (bound.trans_lt h)).and
    (eventually_ge_atTop k)).exists
  apply lt.ne
  clear lt
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have e := stable ((hrec n).trans_lt (by rw [norm_smul, hc, ih, lt_inv_mul_iff₀ hp]; exact h))
    rw [norm_smul, Padic.norm_p, norm_smul, hc, ih] at e
    exact mul_left_cancel₀ (inv_pos.mpr hp).ne' e

private lemma recurrence (s : Finset ℕ) (x : ℕ → ℚ_[p])
    (hx : ∀ i, ‖x i‖ = 1) (hn : ∀ i, ‖x i - 1‖ < (p.val : ℝ)⁻¹)
    (L : ℝ) (hL : 0 ≤ L) (v : ℕ → ℕ → M) (w : ℕ → M)
    (hl : ∀ i, Tendsto (v i) atTop (𝓝 (w i)))
    (hrec : ∀ i k, (p.val : ℚ_[p]) • v i (k+1) = H k (x i) • v i k)
    (hmom : ∀ j : ℕ, ‖∑ i ∈ s, x i ^ j • w i‖ ≤ L)
    (k : ℕ) :
    ‖∑ i ∈ s, v i k‖ ≤ (p.val : ℝ) ^ s.card * L := by
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_lt.le
  induction s using Finset.induction_on generalizing v w k with
  | empty => simpa
  | insert a s ha ih =>
    have bd (m n : ℕ) : ‖∑ i ∈ insert a s, (x i ^ m - x a ^ m) • v i n‖ ≤
        (p.val : ℝ) ^ s.card * L := by
      rw [sum_insert ha, sub_self, zero_smul, zero_add]
      refine ih (fun i n => (x i ^ m - x a ^ m) • v i n)
        (fun i => (x i ^ m - x a ^ m) • w i) (fun i => (hl i).const_smul _) ?_ ?_ n
      · intro i k
        rw [smul_comm (p.val : ℚ_[p]), hrec, smul_comm]
      · intro j
        rw [sum_subset (subset_insert a s) (by
          intro i h h'
          rw [(mem_insert.mp h).resolve_right h', sub_self, zero_smul, smul_zero])]
        have e i : x i ^ j • (x i ^ m - x a ^ m) • w i =
            x i ^ (j+m) • w i - x a ^ m • x i ^ j • w i := by
          rw [sub_smul, smul_sub, pow_add, mul_smul, smul_comm (x a ^ m)]
        simp_rw [e]
        rw [sum_sub_distrib, ← smul_sum]
        exact bound_sub (hmom _) (by rw [norm_smul, norm_pow, hx, one_pow, one_mul]; exact hmom _)
    rw [card_insert_of_notMem ha, pow_succ', mul_assoc]
    refine transfer (fun k => ∑ i ∈ insert a s, v i k) _ (fun k => H k (x a))
      (norm_H (hx a) (hn a)) ?_ _ (tendsto_finsetSum _ fun i _ => hl i) ?_ k
    · intro k
      simp_rw [smul_sum, hrec, ← sum_sub_distrib, ← sub_smul]
      simp_rw [H, ← sum_sub_distrib, sum_smul]
      rw [sum_comm]
      exact bound_sum (by positivity) fun _ _ => bd _ k
    · rw [← mul_assoc, ← pow_succ']
      exact le_trans (by simpa using hmom 0) (le_mul_of_one_le_left hL (one_le_pow₀ hp))

/-! ## Application -/

private def d (t i : ℕ) (a h : ℚ_[p]) (k : ℕ) : ℚ_[p] :=
  if i = t then -(t : ℚ_[p]) * ulog p h
  else primFactor p t i a * ulogDiff p (h ^ ((i:ℤ) - t)) (p.val ^ k)

private lemma diff_rec (x : ℚ_[p]) (k : ℕ) :
    p.val * ulogDiff p x (p.val ^ (k+1)) = H k x * ulogDiff p x (p.val ^ k) := by
  have hp : (p.val : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  simp only [H, ulogDiff, smul_eq_mul, pow_succ, pow_mul, Nat.cast_mul,
    mul_inv_rev, ← geom_sum_mul (x ^ _) p.val]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  ring

private lemma ulog_zpow {x : ℚ_[p]} (hx : ‖x‖ = 1) (n : ℤ) :
    ulog p (x ^ n) = n * ulog p x := by
  have g := isLogUnit_of_norm_one hx
  have ne := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  cases n with
  | ofNat n => simpa [nsmul_eq_mul] using ulog_pow p g n
  | negSucc n =>
    rw [zpow_negSucc, ulog_inv p (g.pow _) (mul_inv_cancel₀ (pow_ne_zero _ ne)),
      ulog_pow _ g, nsmul_eq_mul]
    simp
    ring

variable (t i : ℕ) {a h : ℚ_[p]} (ha : ‖a‖ = 1) (hh : ‖h‖ = 1)
    (hn : ‖h - 1‖ < (p.val : ℝ)⁻¹)

include ha hh in
private lemma d_zero :
    d t i a h 0 = primFactor p t i (a * h) - primFactor p t i a := by
  unfold d primFactor
  split
  · rw [ulog_mul p (isLogUnit_of_norm_one ha) (isLogUnit_of_norm_one hh)]
    ring
  · rw [pow_zero, ulogDiff, Nat.cast_one, inv_one, one_smul, pow_one, mul_zpow]
    ring

private lemma d_rec (k : ℕ) :
    p.val * d t i a h (k+1) = H k (h ^ ((i:ℤ) - t)) * d t i a h k := by
  unfold d
  split
  · subst i
    simp [H]
  · rw [mul_left_comm, diff_rec, mul_left_comm]

include hh hn in
private lemma d_lim :
    Tendsto (d t i a h) atTop (𝓝 (-(t : ℚ_[p]) * ulog p h * a ^ ((i:ℤ) - t))) := by
  by_cases e : i = t
  · subst i
    simp only [sub_self, zpow_zero, mul_one]
    exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun k => _root_.ite_eq_left rfl)
  have ne : (i : ℚ_[p]) - (t : ℚ_[p]) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne e)
  have eq :
      primFactor p t i a * ulog p (h ^ ((i:ℤ) - t)) =
      -(t : ℚ_[p]) * ulog p h * a ^ ((i:ℤ) - t) := by
    rw [primFactor, _root_.ite_eq_right e, ulog_zpow hh]
    push_cast
    field_simp
  rw [← eq]
  have lt : (p.val : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  have q := ulogDiff_tendsto ((zpow_dist hh ((i:ℤ) - t)).trans_lt (hn.trans lt))
    (l := atTop) (f := fun k : ℕ => p.val ^ k)
    (Eventually.of_forall fun _ => pow_ne_zero _ p.prop.ne_zero)
    (by simp only [Nat.cast_pow]; exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rwa [Padic.norm_p]))
  exact (q.const_mul _).congr fun _ => (_root_.ite_eq_right e).symm

include ha hh hn

lemma variation (F : ℕ → M) (C : ℝ) (hC : 0 ≤ C)
    (bd : ∀ j : ℕ, ‖∑ i ∈ range (t+1), (a * h^j)^i • F i‖ ≤ C) :
    ‖primitive p t F (a*h) - primitive p t F a‖ ≤
      (p.val : ℝ) ^ (t+1) * (‖h-1‖ * C) := by
  simp_rw [primitive, ← sum_sub_distrib, ← sub_smul, ← d_zero _ _ ha hh]
  rw [show (p.val : ℝ) ^ (t+1) = (p.val : ℝ) ^ (range (t+1)).card from by rw [card_range]]
  refine recurrence _ (fun i => h ^ ((i:ℤ) - t)) (fun _ => by rw [norm_zpow, hh, one_zpow])
    (fun _ => (zpow_dist hh _).trans_lt hn) _ (by positivity)
    (fun i k => d t i a h k • F i) _ (fun i => (d_lim t i hh hn).smul_const (F i)) ?_ ?_ 0
  · intro i k
    rw [smul_smul, d_rec, mul_smul]
  intro j
  have eq (i : ℕ) :
      (h ^ ((i:ℤ) - t)) ^ j •
        ((-(t : ℚ_[p]) * ulog p h * a ^ ((i:ℤ) - t)) • F i) =
        (-(t : ℚ_[p]) * ulog p h / (a*h^j)^t) • (a*h^j)^i • F i := by
    rw [smul_smul, smul_smul, mul_comm _ (_ * a ^ _), mul_assoc (_ * ulog p h),
      ← zpow_natCast _ j, ← zpow_mul, zpow_mul', zpow_natCast, ← mul_zpow, zpow_sub₀,
      zpow_natCast, zpow_natCast]
    · rw [← mul_div_assoc, div_mul_eq_mul_div]
    · exact norm_ne_zero_iff.mp (by simp [ha, hh])
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have hh' : ‖h-1‖ < 1 / 2 := hn.trans_le (by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp)
  simp_rw [eq, ← smul_sum]
  rw [norm_smul, norm_div, norm_pow, norm_mul a, norm_pow, ha, hh, one_pow, one_mul, one_pow,
    div_one, norm_mul, norm_neg, ulog_norm p hh']
  exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (by
    simpa using (Padic.norm_int_le_one (p := p.val) t))) (bd _) (norm_nonneg _) (norm_nonneg _)

omit hn

private lemma scale :
    h ^ (-(t:ℤ)) * primFactor p t i a * h ^ i =
      primFactor p t i (h*a) + if i=t then t * ulog p h else 0 := by
  have nz := norm_ne_zero_iff.mp (hh.trans_ne one_ne_zero)
  have : h ^ (-(t:ℤ)) * h ^ i = h ^ ((i:ℤ) - t) := by
    rw [sub_eq_add_neg, zpow_add₀ nz, zpow_natCast, mul_comm]
  rw [mul_right_comm, this]
  unfold primFactor
  split
  · subst i
    rw [ulog_mul p (isLogUnit_of_norm_one hh) (isLogUnit_of_norm_one ha), sub_self, zpow_zero]
    ring
  · rw [mul_zpow]
    ring

omit [IsUltrametricDist M] in
/-- Equivariance with anomaly from the log term. -/
lemma equivariance (ht : t ≠ 0) (F G : ℕ → M) (K : M) (σ : M →ₗ[ℚ_[p]] M)
    (hrule : ∀ i ≤ t, σ (F i) = h ^ i • G i + if i=0 then K else 0) :
    h ^ (-(t:ℤ)) • σ (primitive p t F a) =
      primitive p t G (h*a) + (h*a) ^ (-(t:ℤ)) • K + ulog p h • (t : ℚ_[p]) • G t := by
  unfold primitive
  rw [map_sum, smul_sum]
  have hc : h ^ (-(t:ℤ)) * primFactor p t 0 a = (h*a) ^ (-(t:ℤ)) := by
    rw [primFactor, _root_.ite_eq_right (Ne.symm ht), Nat.cast_zero, zero_sub, div_self, Int.natCast_zero,
      zero_sub, one_mul, mul_zpow]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ht)
  trans ∑ i ∈ range (t+1),
    (primFactor p t i (h*a) • G i + (if i=t then ((t : ℚ_[p]) * ulog p h) • G i else 0) +
      (if i=0 then (h*a) ^ (-(t:ℤ)) • K else 0))
  · refine sum_congr rfl fun i hi => ?_
    rw [map_smul, hrule i (Nat.le_of_lt_succ (mem_range.mp hi)), smul_smul, smul_add, smul_smul,
      scale _ _ ha hh, add_smul, ite_smul, zero_smul, smul_ite, smul_zero]
    by_cases e : i = 0
    · subst i; rw [hc]
    · rw [_root_.ite_eq_right e, _root_.ite_eq_right e]
  · rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      _root_.ite_eq_left (by simp), _root_.ite_eq_left (by simp), add_right_comm, mul_comm _ (ulog p h), mul_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
