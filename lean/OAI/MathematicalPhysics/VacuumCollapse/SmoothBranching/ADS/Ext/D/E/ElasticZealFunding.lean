module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealTagging
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Wire
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Funding choke sessions

An eligible payer can transact at the fresh node, on any tag slice,
under today's digit budget. The cash cost (converted to pocket units)
of all the associated launches fits under today's time/axial width —
a little better than funding by itself would guarantee on the fresh
date.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Place Engine.Aurora G.Head

variable [Request] [Design] [Forecast] {m : Menu}

namespace Place.Node.Active
variable {n : Node m} {j : ℕ}

theorem earlier (hn : n.Active j) (h : n.job.kind = .star) :
    n.job.date < n.date := by
  cases n using Node.cases with
  | root job =>
    rcases hn.2 with h'|h' <;> cases h'.symm.trans h
  | kid r arm d hd =>
    exact r.node.birth.trans_lt hd

end Place.Node.Active

variable [Zoom] {b : Book} {a : Atlas b} {g : Roll b.page K}

theorem Place.cash_price [Wire] {p : ℝ} {u : K} {y : Slate m K}
    (h : ∀ r d, Price p (y r (d, .cash) * u)) :
    Price p (Slate.cash y * u) := by
  let G : AddSubgroup K :=
    { carrier := {x | Price p (x * u)}
      zero_mem' := by change Price p (_ * u); rw [zero_mul]; exact .zero
      add_mem' := by
        intro _ _ hx hy
        change Price p (_ * u); rw [add_mul]; exact .add hx hy
      neg_mem' := by
        intro _ hx
        change Price p (_ * u); rw [neg_mul]; exact .neg hx }
  change (∑ t : Ask m, tap y t (t.node.date, .cash)) ∈ G
  exact G.sum_mem fun t _ => Wire.law.tap_ok.band _ _ _ _ (fun r _ _ => h _ _)

theorem Place.cash_put [Wire] {p : ℝ} {u : K} {r : Ray m} {x : Chit m K}
    (h : ∀ d ≤ r.node.date, Price p (x (d, .cash) * u)) :
    Price p (Slate.cash (r.put x) * u) := by
  apply cash_price
  intro r' d
  rw [Ray.put_apply]
  split
  · rw [Ray.cap_at]
    split
    · rename_i hs
      exact h d hs.1
    · rw [zero_mul]; exact .zero
  · rw [Pi.zero_apply, zero_mul]; exact .zero

namespace Age
variable {e : Age}

theorem cash_prior (he : e.Valid b) (hf : 0 < b.f)
    {x : Chit b.page K} {j} (h : Budget a g (e.level b) j x)
    {d : Date b.page} (hd : d.val < e.j) :
    Price (-b.dayT e.t) (x (d, .cash) * b.cashUnit) :=
  ((h _).cash rfl).mono (neg_le_neg ((dayT_strict hf) (he.vintage_old hd he.level.2)).le)

theorem cash_old [Wire] (he : e.Valid b) (hf : 0 < b.f)
    {r : Ray b.page} {x : Chit b.page K} {j}
    (h : Budget a g (e.level b) j x) (old : r.node.date.val < e.j) :
    Price (-b.dayT e.t) (Slate.cash (r.put x) * b.cashUnit) :=
  cash_put fun _ hd => cash_prior he hf h (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hd) old)

theorem cost_range (he : e.Valid b) (hf : 0 < b.f) :
    cost b (e.level b) ∈ Set.Icc (3*b.i 2) (4*b.i 2) := by
  have h : 0 < b.i 2 := by eprice [hf]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [he.level.1]) h.le,
    mul_le_mul_of_nonneg_right (by linarith only [he.level.2]) h.le⟩

theorem budget_price (he : e.Valid b) (hf : 0 < b.f)
    {x : Chit b.page K} {j} (h : Budget a g (e.level b) j x) :
    Price (-(4*b.i 2)) x :=
  h.price.mono (neg_le_neg (cost_range he hf).2)

theorem budget_small (he : e.Valid b) (hf : 0 < b.f)
    {x : Chit b.page K} {j} (h : Budget a g (e.level b) j x) :
    Price (-b.i 4) x :=
  (budget_price he hf h).mono (by eprice [hf])

theorem price_of_can_pay (he : e.Valid b) (hf : 0 < b.f) (low : Low (b.i 2) b.cashUnit)
    {x : K} (h : Price (-b.dayT e.t) (x * b.cashUnit)) :
    Price (-(2*b.i 2)) x := by
  have h' := h.div low
  rw [mul_div_cancel_right₀ _ low.ne_zero] at h'
  exact h'.mono (by
    have ht : b.dayT e.t ≤ b.i 2 := (he.width_time hf).2.trans (by eprice [hf])
    linarith only [ht])

end Age

variable {n : Node b.page}

theorem Place.Node.wage_valid (hp : 0 < n.date.val) :
    (Age.wage n.date.val true).Valid b :=
  Age.wage_valid hp (Nat.le_of_lt_succ n.date.isLt) _

namespace Session.Eligible

variable {s : Session a} (h : s.Eligible g n) (hp : 0 < n.date.val) (hf : 0 < b.f)

include h hp hf in
theorem bill_pay [Wire] (t : Tags b) {r : Ray b.page} (hr : r.node = n) :
    Price (-b.dayT (n.date.val+0.2)) (Slate.cash (r.put (s.pay n t)) * b.cashUnit) := by
  apply cash_put
  intro d hd
  rw [hr] at hd
  rcases hd.eq_or_lt with rfl | hd
  · rw [pay_cash]
    exact h.cash
  · rw [pay_other _ _ _ hd.ne]
    exact Age.cash_prior (Node.wage_valid hp) hf h.parent hd

variable (low : Low (b.i 2) b.cashUnit)

include h hp hf low

theorem cash_price :
    Price (-(2*b.i 2)) s.cash :=
  Age.price_of_can_pay (Node.wage_valid hp) hf low h.cash

theorem budget {j} (hn : n.Active j) (t : Tags b) :
    Budget a g ((Age.wage n.date.val true).level b) n.job (s.pay n t) := by
  rintro ⟨d,i⟩
  by_cases e : d = n.date
  case neg =>
    rw [pay_other _ _ _ e]
    exact h.parent _
  subst d
  have v := Node.wage_valid hp
  have pos : 0 ≤ b.i 2 := by eprice [hf]
  have pos' : n.date ≠ 0 := (show (0 : Date b.page) < n.date from hp).ne'
  refine ⟨s.int_pay n t _, ?_, ?_, ?_,
    fun k e => ((hn.earlier k).ne' (congrArg Prod.fst e)).elim,
    fun k e => ((hn.earlier k).ne' (congrArg Prod.fst e)).elim,
    fun _ e => (pos' (congrArg Prod.fst e)).elim,
    fun _ e => (pos' (congrArg Prod.fst e)).elim,
    fun _ e => (pos' (congrArg Prod.fst e)).elim⟩
  · apply Price.mono (p := -(2*b.i 2)) _ (by linarith only [pos, (Age.cost_range v hf).1])
    cases i with
    | head => rw [pay_head]; exact Price.one.mono (by linarith only [pos])
    | cash => rw [pay_cash]; exact h.cash_price hp hf low
    | foil _ => rw [pay_foil]; exact (price_foil _).mono (by linarith only [pos])
    | _ => simp only [pay, fill, ↓reduceIte]; exact .zero

  · rintro (rfl : i = .cash)
    rw [pay_cash]
    exact h.cash.mono (neg_le_neg ((dayT_strict hf) (v.vintage_new le_rfl v.level.1)).le)
  · rintro (rfl : i = .echo)
    simp only [pay, fill, ↓reduceIte]
    exact .zero

end Session.Eligible

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
