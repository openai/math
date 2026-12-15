module

public import OAI.NumberTheory.Beal.Jets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {p : ℕ} {a b c : ℝ}

variable {K : Type*} [NormedField K] {x y : K}

theorem VBound.zero : VBound p (0 : K) a := by
  rw [VBound, norm_zero]
  positivity

theorem VExact.one : VExact p (1 : K) 0 := by simp [VExact]

theorem VBound.of_norm_le (hx : VBound p x a) (h : ‖y‖ ≤ ‖x‖) : VBound p y a :=
  h.trans hx

theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx

theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by
  rwa [VBound, norm_neg]

theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by
  rwa [VExact, norm_neg]

theorem VBound.add [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x + y) a :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem VBound.sub [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable [hp : Fact p.Prime]

private theorem p_one : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans p_one

theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx ((Real.rpow_le_rpow_left_iff p_one).2 (neg_le_neg h))

theorem VBound.add_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x + y) (min a b) :=
  (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))

theorem VBound.sub_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x - y) (min a b) :=
  (hx.mono (min_le_left ..)).sub (hy.mono (min_le_right ..))

theorem VExact.bound_iff (hx : VExact p x a) : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff p_one, neg_le_neg_iff]

theorem VExact.unique (hx : VExact p x a) (hx' : VExact p x b) : a = b :=
  le_antisymm (hx'.bound_iff.mp hx.bound) (hx.bound_iff.mp hx'.bound)

theorem VExact.norm_lt (hx : VExact p x a) (hy : VBound p y b) (h : a < b) :
    ‖y‖ < ‖x‖ := by
  rw [hx]
  exact lt_of_le_of_lt hy ((Real.rpow_lt_rpow_left_iff p_one).mpr (neg_lt_neg h))

theorem VExact.add_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x + y) a := by
  have hlt := hx.norm_lt hy h
  rw [VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, hx]

theorem VExact.sub_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add_of_lt hy.neg h

theorem VExact.add_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x + y) (min a b) := by
  rcases h.lt_or_gt with h|h
  · rw [min_eq_left h.le]
    exact hx.add_of_lt hy.bound h
  · rw [add_comm, min_eq_right h.le]
    exact hy.add_of_lt hx.bound h

theorem VExact.sub_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x - y) (min a b) := by
  rw [sub_eq_add_neg]
  exact hx.add_of_ne hy.neg h

theorem VExact.ne (hx : VExact p x a) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos p_pos _

theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (x * y) (a + b) := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add p_pos]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

theorem VExact.mul (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x * y) (a + b) := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add p_pos, hx, hy]

theorem VExact.inv (hx : VExact p x a) : VExact p x⁻¹ (-a) := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg p_pos.le]

theorem VBound.div (hx : VBound p x a) (hy : VExact p y b) :
    VBound p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem VExact.div (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem VExact.cancel_left (hx : VExact p x a) (h : VBound p (x * y) (a + b)) :
    VBound p y b := by
  simpa only [mul_div_cancel_left₀ _ hx.ne, add_sub_cancel_left] using h.div hx

theorem VBound.pow (hx : VBound p x a) (n : ℕ) : VBound p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one.bound
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.pow (hx : VExact p x a) (n : ℕ) : VExact p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.log_eq (hx : VExact p x a) : -log ‖x‖ / log p = a := by
  rw [hx, Real.log_rpow p_pos]
  field_simp [(Real.log_pos p_one).ne']

theorem VExact.of_log (hx : x ≠ 0) : VExact p x (-log ‖x‖ / log p) := by
  rw [VExact, Real.rpow_def_of_pos p_pos, neg_div, neg_neg, mul_div_cancel₀ _
    (Real.log_pos p_one).ne', Real.exp_log (norm_pos_iff.mpr hx)]

theorem VExact.exists (hx : x ≠ 0) : ∃ a, VExact p x a :=
  ⟨_, VExact.of_log hx⟩

theorem VExact.of_pow {n : ℕ} (hx : VExact p (x^n) a) (hn : n ≠ 0) :
    VExact p x (a/n) := by
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x)
    (fun h => hx.ne (by rw [h, zero_pow hn]))
  rw [hx.unique (hb.pow n), mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  exact hb

omit hp in
theorem VBound.natCast [IsUltrametricDist K] (n : ℕ) : VBound p (n : K) 0 := by
  rw [VBound, neg_zero, Real.rpow_zero]
  exact IsUltrametricDist.norm_natCast_le_one _ _

theorem VBound.coe {x : PadicAlgCl p} (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound] using h

theorem VExact.coe {x : PadicAlgCl p} (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact] using h

theorem VExact.padic {x : ℚ_[p]} (hx : x ≠ 0) :
    VExact p (algebraMap ℚ_[p] (PadicAlgCl p) x) x.valuation := by
  rw [VExact, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hx,
    ← Int.cast_neg, Real.rpow_intCast]

theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValNat p n) := by
  simpa only [map_natCast, Padic.valuation_natCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.intCast {n : ℤ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValInt p n) := by
  simpa only [map_intCast, Padic.valuation_intCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.ratCast {n : ℚ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValRat p n) := by
  simpa only [map_ratCast, Padic.valuation_ratCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.self : VExact p (p : PadicAlgCl p) 1 := by
  simpa only [padicValNat.self hp.out.one_lt, Nat.cast_one] using
    VExact.natCast (p:=p) hp.out.ne_zero

theorem VExact.prime {q : ℕ} (hq : Nat.Prime q) :
    VExact p (q : PadicAlgCl p) (if p = q then 1 else 0) := by
  split
  next h => subst q; exact VExact.self
  next h =>
    have hv : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr h)
    simpa only [hv, Nat.cast_zero] using VExact.natCast (p:=p) hq.ne_zero

end OAI.NumberTheory.Beal
