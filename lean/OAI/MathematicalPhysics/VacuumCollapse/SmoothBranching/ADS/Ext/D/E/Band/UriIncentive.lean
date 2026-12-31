module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnText
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Incentives

Arithmetic of the price ladder for advancing optical success through
the axial reduction (ADS `dann`, F.D9). The response to a bid is at
a controlled *total* price near the date rate times the order. On the
other hand, after paying for all but one leaf, the cost of installing
the bid on the remaining participant is still suitably large. And we
can afford to install across the boundary between adjacent dates.

The goalpost (`pay_table`) concerns the terminal rate, which has to
match prices in the next year's menu.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place
variable [Request] [Design] [Forecast]

namespace Step

variable [Zoom] (b : Book)

/-- Total price at a given offset from the order. -/
abbrev ask (j : ℕ) (s : ℝ) := b.pay j (Rung.order + s)

abbrev stake := b.f * b.page.v 233.65

def allowance (j : ℕ) := if j = 0 then stake b else ask b j 0.28

/-- Already charged to other leaves. -/
abbrev toll (D : ℕ) := (Rung.order - 1 : ℝ) * b.flameLeaf D

abbrev royalty := b.f * b.page.v 220

private theorem positive : 0 < b.f :=
  mul_pos b.yr.pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans b.page.one_lt_ratio))

theorem bill_pos (j : ℕ) : 0 < b.bill j :=
  mul_pos (positive b) (Rung.fee_pos _ _)

theorem pay_inc (j : ℕ) : StrictMono (b.pay j) :=
  fun _ _ h => mul_lt_mul_of_pos_right h (bill_pos b j)

theorem ask_inc (j : ℕ) : StrictMono (ask b j) :=
  fun _ _ h => pay_inc b j (add_lt_add_of_le_of_lt le_rfl h)

theorem bill_inc : StrictMono b.bill :=
  fun _ _ h => mul_lt_mul_of_pos_left (Rung.fee_strictMono _ h) (positive b)

theorem bill_zero : b.bill 0 = b.f * b.page.v 233.5 := by
  rw [Book.bill, Rung.fee_zero]

theorem bill_succ (j : ℕ) : b.bill (j+1) = Rung.factor * b.bill j := by
  unfold Book.bill
  rw [Rung.fee_succ, ← mul_assoc, mul_comm]

theorem pay_succ (j : ℕ) (x : ℝ) :
    b.pay (j+1) x = b.pay j (x * Rung.factor) := by
  rw [Book.pay, Book.pay, bill_succ, ← mul_assoc]

/-! ## Incentive to gain -/

/-- Carry bonus: the better price toward the end is enough to
open the next round. -/
theorem carry (j : ℕ) : ask b (j+1) 0.293 ≤ ask b j 0.305 := by
  rw [ask, pay_succ]
  exact (pay_inc b j).monotone (by eprice [])

theorem gain_room (j : ℕ) :
    ask b j 0.28 + b.i 8 ≤ ask b j 0.293 := by
  have k : b.i 8 ≤ 0.013 * b.bill 0 := by
    rw [bill_zero]
    eprice [positive b]
  have h := k.trans (mul_le_mul_of_nonneg_left
    ((bill_inc b).monotone (Nat.zero_le j)) (by norm_num))
  rw [ask, ask, Book.pay, Book.pay]
  rw [← show (0.28+0.013:ℝ) = 0.293 by norm_num, ← add_assoc,
      add_mul (_ + _)]
  exact add_le_add le_rfl h

theorem gain_pos : 0 < b.i 8 := by eprice [positive b]

/-! ## Charging leaves -/

omit [Zoom] [Forecast] in
private theorem order_le : 1 ≤ (Rung.order : ℝ) := by eprice []

theorem leaf_inc : StrictMono b.leaf :=
  fun _ _ h => mul_lt_mul_of_pos_left (bill_inc b h) (by positivity)

theorem pay_floor (j : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    b.f * b.page.v 233.5 ≤ b.pay j r :=
  (bill_zero b).ge.trans (((bill_inc b).monotone (Nat.zero_le j)).trans
    (le_mul_of_one_le_left (bill_pos b j).le hr))

private theorem leaf_start (j : ℕ) : b.f * b.page.v 233.5 ≤ b.leaf j :=
  pay_floor b j (le_add_of_nonneg_right (by positivity))

/-- Leaf purchase today after charging through tomorrow. -/
theorem charge_full {j D : ℕ} (k : D ≤ j+1) (hd : 0 < D) :
    b.leaf j ≤ ask b j 0.28 - toll b D := by
  rw [toll, Book.flameLeaf, ite_eq_right hd.ne']
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left
    ((leaf_inc b).monotone k) (sub_nonneg.mpr order_le)) _)
  rw [Book.leaf, Book.leaf, pay_succ, ask, Book.pay, Book.pay, Book.pay,
      ← mul_assoc (_ - 1), ← sub_mul]
  exact mul_le_mul_of_nonneg_right (by eprice []) (bill_pos b j).le

theorem cut_leaf : b.cutLeaf = b.f * b.page.v 233.6 := ite_eq_left rfl

theorem ask_first : ask b 1 0.293 ≤ b.cutLeaf := by
  rw [cut_leaf, ask, pay_succ b 0, Book.pay, bill_zero]
  eprice [positive b]

theorem flame_first {D : ℕ} (k : D ≤ 1) :
    b.flameLeaf D ≤ b.cutLeaf := by
  by_cases hd : D = 0
  · rw [hd]
  rw [Book.flameLeaf, ite_eq_right hd]
  exact le_trans ((leaf_inc b).monotone k)
    (le_trans ((pay_inc b 1).monotone (by eprice [])) (ask_first b))

theorem toll_cut {D : ℕ} (k : D ≤ 1) :
    b.cutLeaf ≤ allowance b 0 - toll b D - royalty b := by
  rw [allowance, ite_eq_left rfl]
  refine le_trans ?_ (sub_le_sub (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (flame_first b k) (sub_nonneg.mpr order_le)) _) le_rfl)
  rw [cut_leaf]
  eprice [positive b]

theorem bill_fits {j D : ℕ} (k : D = j ∨ D = j+1) :
    b.f * b.page.v 233.5 ≤ allowance b j - toll b D := by
  have le : D ≤ j+1 := k.elim (fun e => e.le.trans (Nat.le_succ _)) Eq.le
  by_cases hj : j = 0
  · subst j
    refine le_trans ?_ (add_le_of_le_sub_right (toll_cut b le))
    rw [cut_leaf]
    eprice [positive b]
  rw [allowance, ite_eq_right hj]
  exact (leaf_start b j).trans (charge_full b le (by omega))

theorem deposit_fits : b.f * b.page.v 233.40 ≤ b.f * b.page.v 233.5 - royalty b := by
  eprice [positive b]

theorem toll_fits {j D : ℕ} (k : D = j ∨ D = j+1) :
    b.f * b.page.v 233.40 ≤ allowance b j - toll b D - royalty b :=
  (deposit_fits b).trans (sub_le_sub (bill_fits b k) le_rfl)

end Step

/-! ## Terminal pay -/

section

private abbrev terminal (m : Menu) := (m.ratio : ℝ) * m.v 234.5 * 1e47

private theorem terminal_year (z : Year) : z.P 1 = z.x * terminal z.menu := by
  unfold Year.P Year.p Year.f terminal
  rw [show (1 : Year.Rank).val = 1 from rfl, pow_one]
  ring

variable {m n : Menu}

private theorem slots_lower (h : m.Next n) : terminal m ≤ terminal n :=
  mul_le_mul_of_nonneg_right (mul_le_mul
    (Nat.cast_le.mpr (h.le _)) (Nat.cast_le.mpr (h.le _))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)

/-- A change of at most one slot index unit on either factor. -/
private theorem slots_upper (h : m.Next n) :
    99 * terminal n ≤ 100 * terminal m := by
  have step (q : ℚ) : (n.v q : ℝ) ≤ m.v q + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr (h.small q)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
    (step _) (step _) (Nat.cast_nonneg _) (by positivity)) (by norm_num)) (by norm_num)) ?_
  eprice []

theorem year1_pos (z : Year) : 0 < z.P 1 := by
  rw [terminal_year]
  exact mul_pos z.pos (by eprice [])

/-- The terminal total price at interaction order sits between
99 and 201 times the next year’s price unit on O. -/
theorem pay_table [Zoom] {b : Book} {z : Year}
    (hx : z.x = b.f) (hn : b.page.Next z.menu) :
    99 * z.P 1 ≤ b.pay (Rung.steps b.page) Rung.order ∧
    b.pay (Rung.steps b.page) Rung.order ≤ 201 * z.P 1 := by
  have ht : Rung.top b.page = 100 * terminal b.page := by
    unfold Rung.top terminal
    ring
  rw [Book.pay, Book.bill, mul_left_comm (Rung.order : ℝ)]
  constructor
  · rw [terminal_year, hx, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Rung.top_le _)) (Step.positive b).le
    rw [ht]
    exact slots_upper hn
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (by norm_num : (200:ℝ) ≤ 201) (year1_pos z).le)
    rw [terminal_year, hx, mul_left_comm 200]
    refine mul_le_mul_of_nonneg_left
      ((Rung.le_top _ le_rfl).trans ?_) (Step.positive b).le
    rw [ht, ← mul_assoc, show (2:ℝ)*100 = 200 by norm_num]
    exact mul_le_mul_of_nonneg_left (slots_lower hn) (by norm_num)

end

namespace Step

theorem year_gap (z : Year) :
    2 * (201 * z.P 1) ≤ 9.62 * z.P 2 := by
  have e : z.P 2 = (10^32)*z.P 1 := by
    unfold Year.P Year.p
    rw [show (1 : Year.Rank).val = 1 from rfl, show (2 : Year.Rank).val = 2 from rfl]
    ring
  rw [e, ← mul_assoc 9.62, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (year1_pos z).le

variable [Zoom] {b : Book} {z : Year}
variable (hx : z.x = b.f) (hn : b.page.Next z.menu)

theorem cap_terminal {j : ℕ} (hj : j ≤ Rung.steps b.page) :
    ask b j 0.318 ≤ 2 * b.pay (Rung.steps b.page) Rung.order := by
  unfold ask Book.pay
  rw [← mul_assoc 2]
  exact mul_le_mul (by eprice []) ((bill_inc b).monotone hj) (bill_pos b j).le (by positivity)

include hx hn

theorem ask_cap {j : ℕ} (hj : j ≤ Rung.steps b.page) :
    ask b j 0.318 ≤ 9.62 * z.P 2 :=
  (cap_terminal hj).trans ((mul_le_mul_of_nonneg_left (pay_table hx hn).2
    (by norm_num)).trans (year_gap z))

theorem ask_last :
    9.62 * z.P 1 ≤ ask b (Rung.steps b.page) 0.28 :=
  le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num)
    (year1_pos z).le) (pay_table hx hn).1) <|
    (pay_inc b _).monotone (le_add_of_nonneg_right (by norm_num))

end Step

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
