module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Model

/-!
# An error schedule for dyadic increments

Slope v². Plain error `v²*O(b)` per low copy is absorbed by
an order term summable near zero like v, and by a polynomial in v
per low copy (plain) or only per step (marked). At sufficiently large v
the crucial entropy leaks in marked perturbations are paid for by slope alone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Real (exp)

def cutoff (C : ℝ) : ℝ := 5000 * C

def A (d C : ℝ) : ℝ := 10^5 * d * C * (1+cutoff C)^4

def allowance (d C m k v : ℝ) : ℝ :=
  A d C * (m * (v/(1+v)) + k*v^3)

def wgt (v : ℝ) : ℝ := v/(1+v)^2

def budget (v : ℝ) : ℝ := 1000 / wgt v

variable {v : ℝ}

theorem wgt_pos (hv : 0 < v) : 0 < wgt v := by unfold wgt; positivity

theorem wgt_bounds (hv : 0 < v) :
    wgt v ≤ v ∧ wgt v ≤ 1 ∧ v * wgt v ≤ 1 := by
  unfold wgt
  constructor
  · exact div_le_self hv.le (one_le_pow₀ (by linarith))
  constructor
  · field_simp; nlinarith
  · field_simp; nlinarith

theorem budget_ge (hv : 0 < v) : 100 ≤ budget v :=
  (le_div_iff₀ (wgt_pos hv)).mpr (by linarith [(wgt_bounds hv).2.1])


private theorem precision (hv : 0 < v) : exp (-budget v) ≤ wgt v ^ 3 / 1000 := by
  have hp := wgt_pos hv
  have : exp (-(budget v/3)) ≤ wgt v / 10 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      1 = wgt v / 10 * (10 / wgt v) := by field_simp
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ (Real.add_one_le_exp _)
        unfold budget
        field_simp
        linarith
  have := pow_le_pow_left₀ (Real.exp_pos _).le this 3
  rw [← Real.exp_nat_mul, show ↑(3:ℕ)*-(budget v/3) = -budget v by push_cast; ring,
    div_pow] at this
  norm_num at this
  exact this

theorem budget_cost (hv : 0 < v) :
    200 * exp (-budget v) ≤ v^2/2 := by
  obtain ⟨h₁,h₂,_⟩ := wgt_bounds hv
  have hp := wgt_pos hv
  have h : wgt v ^ 2 * wgt v ≤ v^2 * 1 := by gcongr
  linarith [precision hv, sq_nonneg v]

theorem budget_error (hv : 0 < v) : exp (-budget v) ≤ 0.005 := by
  have h := pow_le_pow_left₀ (wgt_pos hv).le (wgt_bounds hv).2.1 3
  linarith [precision hv]

private theorem budget_le (hv : 1 ≤ v) :
    budget v ≤ 4000 * v := by
  have : 0 < v := by linarith
  unfold budget wgt
  field_simp
  nlinarith


variable {d C : ℝ} (hd : 1 ≤ d) (hC : 1 ≤ C)

include hC

theorem cutoff_ge : 1 ≤ cutoff C := by unfold cutoff; linarith

theorem budget_pay (hv : cutoff C ≤ v) : C * budget v ≤ v^2 := by
  have hv' := (cutoff_ge hC).trans hv
  unfold cutoff at hv
  have h : 0 < C := by linarith
  have : 4000*C ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  linear_combination C * budget_le hv' + v * this

include hd

theorem A_lower : 10^5*d*C ≤ A d C := by
  have d0 : 0 < d := by linarith
  have C0 : 0 < C := by linarith
  have := cutoff_ge hC
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))

theorem A_one : 1 ≤ A d C :=
  (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hd) hC).trans
    (A_lower hd hC)

theorem allowance_nonneg {m k} (hm : 0 ≤ m) (hk : 0 ≤ k) (hv : 0 ≤ v) :
    0 ≤ allowance d C m k v := by
  have : 0 < A d C := zero_lt_one.trans_le (A_one hd hC)
  unfold allowance
  positivity


omit hd hC in
private theorem small_error {m L} (hL : 0 ≤ L) (hm : L ≤ m) (hv : 0 < v) :
    (101+4*v^2)*L*exp (-budget v) + 6*v^2*m*exp (-budget v) ≤ m*wgt v := by
  obtain ⟨_,h₂,h₃⟩ := wgt_bounds hv
  have hp := wgt_pos hv
  have hm0 : 0 ≤ m := hL.trans hm
  calc
    _ ≤ (101+4*v^2)*m*(wgt v^3/1000) + 6*v^2*m*(wgt v^3/1000) := by
      gcongr <;> exact precision hv
    _ = m*wgt v * ((101*wgt v^2 + 10*(v*wgt v)^2)/1000) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (by linarith [pow_le_pow_left₀ hp.le h₂ 2,
        pow_le_pow_left₀ (by positivity) h₃ 2])

theorem allowance_step {L m k D₀ : ℝ} (hL : 0 ≤ L) (hm : L ≤ m) (hk : 0 ≤ k)
    (hv : 0 < v)
    (h : (v ≤ cutoff C ∧ D₀ ≤ C * L * budget v) ∨
         (cutoff C ≤ v ∧ D₀ ≤ C * k * budget v)) :
    4*v^2*d*D₀ + (101+4*v^2)*L*exp (-budget v) + 6*v^2*m*exp (-budget v) ≤
      allowance d C m k (2*v) - allowance d C m k v := by
  have d0 : 0 < d := by linarith
  have C0 : 0 < C := by linarith
  have hm0 := hL.trans hm

  have hc : 0 < cutoff C := zero_lt_one.trans_le (cutoff_ge hC)
  have hp := wgt_pos hv
  have hA : 10 ≤ A d C := by
    refine le_trans ?_ (A_lower hd hC)
    calc
      (10:ℝ) ≤ 10^5*1*1 := by norm_num
      _ ≤ _ := by gcongr
  have hA0 : 0 < A d C := by linarith
  have gap : wgt v / 2 ≤ 2*v/(1+2*v) - v/(1+v) := by
    unfold wgt
    field_simp
    nlinarith
  have major : 4*v^2*d*D₀ ≤ A d C / 4 * m * wgt v + A d C * 7*k*v^3 := by
    rcases h with ⟨ht,hD⟩|⟨ht,hD⟩
    · apply le_add_of_le_of_nonneg _ (by positivity)
      calc
        _ ≤ 4*v^2*d*(C * L * budget v) := by gcongr
        _ = 4000*d*C*(1+v)^4 * L * wgt v := by unfold budget wgt; field_simp; ring
        _ ≤ (10^5/4)*d*C*(1+cutoff C)^4 * m * wgt v := by gcongr; norm_num
        _ = _ := by unfold A; ring
    · apply le_add_of_nonneg_of_le (by positivity)
      calc
        _ ≤ 4*v^2*d*(C*k*budget v) := by gcongr
        _ ≤ 4*v^2*d*(C*k*(4000*v)) := by
          gcongr
          exact budget_le ((cutoff_ge hC).trans ht)
        _ = (16000/7*d*C)*7*k*v^3 := by ring
        _ ≤ _ := by
          gcongr
          exact le_trans (by gcongr; norm_num) (A_lower hd hC)

  have h4 : 4 ≤ A d C := by linarith
  unfold allowance
  linear_combination major + small_error hL hm hv + A d C * m * gap + m*wgt v*(h4/4)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
