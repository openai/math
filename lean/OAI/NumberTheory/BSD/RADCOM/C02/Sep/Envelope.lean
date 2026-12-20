module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.CrossUpper

/-!
# Numerical test price bounds

From finite-distance burst estimates plus the charge for units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Plan
open Real Fare

variable (r : Plan)

/-- Price upper bound for the main tests (plus a small unit charge). -/
def peak (k : ℕ) (s : ℝ) : ℝ :=
  8 * r.u k * exp (-s / (4*r.u k))

def charge (t : ℝ) : ℝ := r.h * ((r.D : ℝ)^2 * exp (t / r.h))

private lemma small_charge {q t : ℝ} (hq : -1 ≤ q)
    (ht : t ≤ -r.M - q ∨ (r.M ≤ q ∧ t ≤ -q)) :
    charge r t ≤ r.h * exp (-4*(1+q)) := by
  -- enough: t ≤ -M/4 -(1+q)/2
  have hh := r.h_pos
  have hM : 2 ≤ r.M := by
    rw [← mul_le_mul_iff_right₀ hh, r.hM]; linarith [r.h_small]
  have hb : t ≤ -r.M/4 - (1+q)/2 := by rcases ht with h|⟨_,_⟩ <;> linarith
  unfold charge
  rw [mul_le_mul_iff_right₀ hh, show (r.D : ℝ)^2 = exp (2*log r.D) by
    rw [two_mul, exp_add, exp_log (by exact_mod_cast (show 0 < r.D by have := r.ge; omega)), pow_two], ← exp_add, exp_le_exp]
  have hq' : 0 ≤ 1+q := by linarith
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hh)]
  have hh' : r.h ≤ 1/8 := by linarith [r.h_small]
  linear_combination 2 * r.sq_log + r.h * hb - (1/4) * r.hM +
    (4*r.h*(1+q)) * hh' + r.h * div_mul_cancel₀ t hh.ne'

private lemma decay_exp {q : ℝ} (hq : -1 ≤ q) :
    (2+q)^4 * exp (-4*(1+q)) ≤ 1 := by
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num, exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (1+q)]) _

lemma late {q : ℝ} (hq : r.M ≤ q) :
    (2+q)^4 * charge r (-q) ≤ 1e-8 := by
  have h : -1 ≤ q := by linarith [r.M_pos]
  have := r.h_pos
  linear_combination (2+q)^4 * r.small_charge h (Or.inr ⟨hq, le_rfl⟩) +
    r.h * decay_exp h + r.h_small

/-- The estimate at all breadth parameters, for price x at trajectory step q. -/
def Bound (k : ℕ) (s q x : ℝ) : Prop :=
  ∀ J : ℝ, 0 < J →
    x ≤ 2 * burst r.h (log k) J ((s + q)/2) + r.charge (-r.M - q)

private lemma charge_le {q : ℝ} (hq : -1 ≤ q) :
    charge r (-r.M - q) ≤ r.ρ := by
  refine (r.small_charge hq (Or.inl le_rfl)).trans
    ((mul_le_of_le_one_right r.h_pos.le (exp_le_one_iff.mpr ?_)).trans r.h_le)
  linarith

variable {r} {s q x : ℝ} {k : ℕ}

lemma Bound.normal (b : r.Bound k s 0 x) (hk : 0 < k) (hs : 0 ≤ s) :
    x ≤ r.peak k s + r.ρ := by
  let u := r.u k
  have hu : 0 < u := r.u_pos k
  refine (b _ hu).trans (add_le_add ?_ (r.charge_le (by norm_num)))
  rw [add_zero]; unfold burst peak
  let w := breadth r.h u
  obtain ⟨hw, hw'⟩ := breadth_bounds r.h_pos.le hu.le
  have hw2 : w ≤ 2*u := by change u ≤ w at hw; change w ≤ u + _ at hw'; linarith [r.h_u k]
  have hw0 : 0 < w := hu.trans_le hw
  have hc : r.h^2 * log k ≤ u^2 := by
    rw [← sq_sqrt (log_nonneg (by exact_mod_cast hk)), ← mul_pow]
    have := r.h_pos
    gcongr; unfold u Plan.u; linarith
  calc
    _ ≤ 2 * (2*u * exp (1/2 + -s/(4*u))) := by
      gcongr
      change (_ - _)/w ≤ _
      rw [sub_div, neg_div, ← sub_eq_add_neg]
      apply sub_le_sub
      · rw [div_le_iff₀ hw0, div_le_iff₀ (by positivity)]
        linear_combination hc + u*hw
      · rw [div_div]
        gcongr 1; linarith
    _ ≤ 2 * (2*u * (2 * exp (-s/(4*u)))) := by
      rw [exp_add]; gcongr
      exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    _ = _ := by dsimp only [u]; ring

lemma Bound.crude (b : r.Bound k s q x) (hk : 0 < k) (hle : k ≤ r.D)
    (hs : 0 ≤ s) (hq : -1 ≤ q) : x ≤ 100 := by
  have hc : r.h^2 * log k ≤ 0.25 := by
    rw [← r.sq_log]
    gcongr
  have ⟨hw, hw'⟩ := breadth_bounds r.h_pos.le (show (0:ℝ) ≤ 1 by norm_num)
  refine (b 1 (by norm_num)).trans ?_
  calc
    _ ≤ 2 * (2 * exp 0.8) + r.ρ := by
      refine add_le_add ?_ (r.charge_le hq)
      unfold burst; gcongr
      · linarith [r.h_small]
      · rw [div_le_iff₀ (by linarith)]; linarith
    _ ≤ _ := by
      linear_combination 4 * exp_bound_div_one_sub_of_interval
        (show (0:ℝ) ≤ 0.8 by norm_num) (by norm_num) + r.ρ_small

private lemma tail_exp : exp (-32) ≤ 5e-10 := by
  have h : (2:ℝ)^32 ≤ exp 32 := by
    rw [show (32:ℝ) = ↑(32:ℕ)*1 by norm_num, exp_nat_mul]
    gcongr; linarith [add_one_le_exp 1]
  rw [exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
  exact le_trans (by norm_num) h

lemma Bound.swap (b : r.Bound r.D 10 q x) (hq : -1 ≤ q) :
    (2+q)^4 * x ≤ 1e-9 := by
  have ⟨hw, hw'⟩ := breadth_bounds r.h_pos.le (show (0:ℝ) ≤ 1/16 by norm_num)
  have hw2 : breadth r.h (1/16) ≤ 0.07 := by linarith [r.h_small]
  have hb : x ≤ 1e-9 * exp (-4*(1+q)) := calc
    _ ≤ _ := b (1/16) (by norm_num)
    _ ≤ 2 * (0.07 * exp (-32 + -4*(1+q))) + r.h * exp (-4*(1+q)) := by
      refine add_le_add ?_ (r.small_charge hq (Or.inl le_rfl))
      unfold burst; gcongr
      rw [div_le_iff₀ (by linarith), r.sq_log]
      nlinarith
    _ ≤ _ := by
      rw [exp_add, ← mul_assoc (0.07:ℝ), ← mul_assoc, ← add_mul]
      gcongr; linarith [tail_exp, r.h_small]
  linear_combination (2+q)^4 * hb + 1e-9 * decay_exp hq

end OAI.NumberTheory.BSD.RADCOM.Sep.Plan
