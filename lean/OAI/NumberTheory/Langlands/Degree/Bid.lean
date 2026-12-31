module

public import OAI.NumberTheory.Langlands.Degree.Levy
public import OAI.Optimization.Langlands.Fee.Play
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! From degree optima to fee optima. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Degree

open Real (exp log)

variable {L : Type*} [Lattice L] [Ranked L]

/-- Gap charge at strike `r`, target `x`. -/
def charge (r : ℝ) (x u : L) : ℝ :=
  r * gap u x + (1-r) * gap x u

lemma charge_half (x u : L) : charge (1/2) x u = rdist x u / 2 := by
  unfold charge rdist; ring

lemma charge_eq (r : ℝ) (x u : L) :
    charge r x u = r * rk u + (1-r) * rk x - rk (u ⊓ x) := by
  unfold charge gap; rw [inf_comm x u]; ring

lemma charge_lip {r : ℝ} (hr : r ∈ Set.Ioc 0 1) (x u v : L) :
    charge r x u ≤ charge r x v + rdist u v := by
  have h₁ : gap u x ≤ rdist u v + gap v x :=
    (gap_triangle ..).trans (add_le_add (gap_le_rdist ..) le_rfl)
  have h₂ : gap x u ≤ gap x v + rdist u v := by
    rw [rdist_comm]
    exact (gap_triangle ..).trans (add_le_add le_rfl (gap_le_rdist ..))
  unfold charge
  linarith [mul_le_mul_of_nonneg_left h₁ hr.1.le,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr.2)]

variable [BoundedOrder L] (D : Degree L)

/-- Degree-minus-charge is maximized at u, with normalized cost k. -/
structure Bid (t r : ℝ) (x u : L) (k : ℝ) : Prop where
  lower : ↑(exp t * (charge r x u - k)) ≤ D u
  upper (v) : D v ≤ ↑(exp t * (charge r x v - k))

variable (h : ∀ x, D x ≤ 0) (ht : D ⊤ = 0)

lemma pay_fee (t r : ℝ) (x u : L) :
    (D.fee h ht t).pay r x u = D.levy t u + charge r x u :=
  add_assoc ..

namespace Bid
variable {D} {t r : ℝ} {x u : L} {k : ℝ}

lemma ne_bot (hb : D.Bid t r x u k) : D u ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le hb.lower).ne'

lemma le_pay (hb : D.Bid t r x u k) (hr : r ∈ Set.Ioc 0 1) (v : L) :
    k ≤ (D.fee h ht t).pay r x v := by
  rw [pay_fee, ← sub_le_iff_le_add, le_levy_iff]
  intro w
  exact (hb.upper w).trans (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (by
      linarith [charge_lip hr x w v, rdist_comm w v]) (Real.exp_nonneg _)))

lemma pay_eq (hb : D.Bid t r x u k) (hr : r ∈ Set.Ioc 0 1) :
    (D.fee h ht t).pay r x u = k := by
  refine le_antisymm ?_ (hb.le_pay h ht hr _)
  have ha := EReal.coe_le_coe_iff.mp (hb.lower.trans (D.le_neg_levy t u))
  rw [pay_fee]
  apply le_of_mul_le_mul_left _ (Real.exp_pos t)
  linarith

lemma near (hb : D.Bid t r x u k) (hr : r ∈ Set.Ioc 0 1) :
    (D.fee h ht t).Near r x u 0 := by
  intro v
  rw [add_zero, hb.pay_eq h ht hr]
  exact hb.le_pay h ht hr _

omit [BoundedOrder L] in
private lemma half_exp (t : ℝ) (x u : L) (k : ℝ) :
    exp (t + log 2) * (charge (1/2) x u - k) =
    exp t * (rdist x u - 2*k) := by
  rw [Real.exp_add, Real.exp_log zero_lt_two, charge_half]; ring

lemma levy_half (hb : D.Bid (t + log 2) (1/2) x u k) :
    D.levy t x = 2*k := by
  apply le_antisymm
  · have ha := EReal.coe_le_coe_iff.mp (hb.lower.trans (D.le_levy t x u))
    rw [half_exp] at ha
    exact (sub_le_sub_iff_left _).mp (le_of_mul_le_mul_left ha (Real.exp_pos t))
  · apply D.le_levy_iff.mpr
    intro y
    rw [← half_exp]
    exact hb.upper _

lemma quote (hb : D.Bid (t + log 2) (1/2) x u k) :
    (D.fee h ht t) x = 2 * (D.fee h ht (t + log 2)).pay (1/2) x u := by
  rw [hb.pay_eq h ht ⟨one_half_pos, (half_lt_self one_pos).le⟩]
  exact hb.levy_half

lemma bound (hb : D.Bid (t + log 2) (1/2) x u k) (s : ℝ) :
    D.levy s u ≤ exp (t-s) * D.levy t x := by
  have ha := EReal.coe_le_coe_iff.mp (hb.lower.trans (D.le_neg_levy s u))
  rw [half_exp] at ha
  rw [hb.levy_half, Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_nonneg (Real.exp_nonneg t) (rdist_nonneg x u)]

end Bid
end OAI.NumberTheory.Langlands.Degree
