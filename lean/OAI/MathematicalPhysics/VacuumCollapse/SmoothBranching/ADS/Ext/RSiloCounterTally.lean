module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterMeter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Pen economy calculations

Here are elementary inequalities used in budgeting compact packets
(ADS `breact`, palette construction). All just on menus and years,
covering both long and short meters.

We give deliberately loose bounds; spacers between slots absorb very
large constant factors in the bookkeeping.

* widths: charge is affordable at every shelf;
* colors: we can have a palette per wing in both years and even leave
  space for a contingent of extra colors;
* fees: we can afford increasing edge bandwidths and still control
  cumulative width losses up to evaluation depth;
* prices: truncation through depth gives room to spare for price caps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

variable [Request] [Design] [Forecast]

/-! ## The toll schedule -/

namespace Toll

variable {t : Toll} {y : Year} {u : ℝ}

theorem base_range (h : y.uThin ≤ u) (h' : u ≤ y.uRich) :
    (base y).Valid y u where
  charge_min := by dsimp [base]; eprice [y.pos]
  charge_max := le_rfl
  η := rfl
  fee_nonneg := by dsimp [base]; eprice [y.pos]
  fee_max := le_rfl
  cap := by dsimp [base]; eprice [y.pos]
  start := by dsimp [base]; eprice [y.pos, h]
  finish := by dsimp [base]; eprice [y.pos, h']

private theorem range_nonempty (y : Year) : y.uThin ≤ y.uRich := by
  eprice [y.pos]

theorem base_thin (y : Year) : (base y).Valid y y.uThin := base_range le_rfl (range_nonempty y)

theorem base_rich (y : Year) : (base y).Valid y y.uRich := base_range (range_nonempty y) le_rfl

theorem zero_valid (y : Year) : (zero y).Valid y 0 where
  charge_min := (base_thin y).charge_min
  charge_max := le_rfl
  η := rfl
  fee_nonneg := le_rfl
  fee_max := (base_thin y).fee_nonneg
  cap := by dsimp [zero]; eprice [y.pos]
  start := by simp [zero]
  finish := by simp [zero]

namespace Valid

variable (h : t.Valid y u)
include h

theorem η_pos : 0 < t.η := by
  rw [h.η]
  eprice [y.pos]

theorem η_le : t.η ≤ t.charge := by
  rw [h.η]
  exact le_trans (by eprice [y.pos]) h.charge_min

theorem charge_pos : 0 < t.charge := h.η_pos.trans_le h.η_le

theorem wide_nonneg : 0 ≤ t.wide := mul_nonneg h.fee_nonneg (Nat.cast_nonneg _)

theorem wide_le_u : t.wide ≤ u :=
  le_trans
    (mul_le_mul_of_nonneg_left (by eprice []) h.fee_nonneg)
    h.start

theorem u_nonneg : 0 ≤ u := h.wide_nonneg.trans h.wide_le_u

theorem u_le_cap : u ≤ t.cap :=
  le_trans (le_add_of_nonneg_right (mul_nonneg h.fee_nonneg (Nat.cast_nonneg _))) h.finish

theorem wide_le : t.wide ≤ t.charge := h.wide_le_u.trans (h.u_le_cap.trans h.cap)

theorem fast_min (a : Year.Cell) : t.fee ≤ t.hFast a :=
  le_mul_of_one_le_right h.fee_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem fast_guest (a : Year.Cell) :
    t.hFast a + t.fee ≤ t.hGuest := by
  rw [hFast, ← mul_add_one]
  apply mul_le_mul_of_nonneg_left _ h.fee_nonneg
  eprice [a.index_lt]

theorem guest_nonneg : 0 ≤ t.hGuest :=
  mul_nonneg h.fee_nonneg (Nat.cast_nonneg _)

theorem guest_bound : t.hGuest + t.hGuest ≤ t.wide := by
  unfold hGuest
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ h.fee_nonneg
  eprice []

theorem guest_slow (a : Year.Cell) : t.hGuest + t.fee ≤ t.hSlow a :=
  add_le_add_right (h.fast_min a) _

theorem fast_range (a : Year.Cell) :
    t.fee ≤ t.hFast a ∧ t.hFast a + t.fee ≤ t.wide :=
  ⟨h.fast_min _, (h.fast_guest _).trans ((le_add_of_nonneg_right h.guest_nonneg).trans h.guest_bound)⟩

theorem slow_range (a : Year.Cell) :
    t.fee ≤ t.hSlow a ∧ t.hSlow a + t.fee ≤ t.wide := by
  refine ⟨le_trans (le_add_of_nonneg_left h.guest_nonneg) (h.guest_slow _), ?_⟩
  rw [hSlow, add_assoc]
  exact (add_le_add_right (h.fast_guest a) _).trans h.guest_bound

/-- Bandwidth increment at least the fee. -/
theorem fast_step {a b : Year.Cell} (hab : a < b) : t.hFast a + t.fee ≤ t.hFast b := by
  rw [hFast, ← mul_add_one]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (by exact_mod_cast (hab : a.index + 1 ≤ b.index)) _) h.fee_nonneg

theorem slow_step {a b : Year.Cell} (hab : a < b) : t.hSlow a + t.fee ≤ t.hSlow b := by
  rw [hSlow, add_assoc]
  exact add_le_add_right (h.fast_step hab) _

end Valid
end Toll

/-- Dues net of a little slack. -/
def Year.netDues (y : Year) : ℝ := 9/10 * y.dues

namespace Counter

/-! ## Mileage -/

theorem fare_ge (k : Year) (j : Year.Rank) (l b : Bool) : k.cheap j ≤ k.fare j l b := by
  have hn : 0 ≤ k.p j :=
    mul_nonneg (mul_nonneg k.f_pos.le (Nat.cast_nonneg _)) (by positivity)
  unfold Year.fare
  split
  · split
    · exact le_rfl
    · exact le_mul_of_one_le_left (div_nonneg hn (by positivity)) (by norm_num)
  · exact div_le_self hn (by norm_num)

theorem fare_margin (k : Year) (j : Year.Rank) (l b : Bool) (a : Year.Page) (i : ℕ) :
    0.99 * k.cheap j ≤ k.fare j l b - k.width a i := by
  rw [le_sub_iff_add_le]
  apply le_trans _ (fare_ge ..)
  have h : k.width a i ≤ 0.01 * k.cheap j :=
    (k.width_bounds ..).2.le.trans (by eprice [k.pos])
  linarith only [h]

namespace Mileage

/-- One of the years at this mileage. -/
def Here (m : Mileage) (k : Year) : Prop := k = m.y ∨ k = m.z

theorem now (m : Mileage) : m.Here m.y := .inl rfl
theorem ahead (m : Mileage) : m.Here m.z := .inr rfl

namespace OK

variable {m : Mileage} {k : Year} (h : m.OK)
include h

theorem x_mono : m.y.x ≤ m.z.x := by
  rcases h with h | h
  · rw [h]
  · rw [h.2]
    exact le_mul_of_one_le_right m.y.pos.le (by exact_mod_cast m.y.menu.one_lt_ratio.le)

theorem x_limit : m.z.x ≤ m.y.f := by
  rcases h with h | h
  · rw [h]
    exact le_mul_of_one_le_right m.y.pos.le (by exact_mod_cast m.y.menu.one_lt_ratio.le)
  · exact h.2.le

theorem x_bounds (hk : m.Here k) : m.y.x ≤ k.x ∧ k.x ≤ m.z.x := by
  rcases hk with rfl | rfl
  · exact ⟨le_rfl, h.x_mono⟩
  · exact ⟨h.x_mono, le_rfl⟩

theorem tests (hk : m.Here k) : m.y.depth ≤ k.tests := by
  have hm : m.y.depth ≤ k.depth := by
    rcases hk with rfl | rfl
    · exact le_rfl
    · exact h.depth
  exact hm.trans ((k.menu.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le)

/-- Wave fares exceed dues. -/
theorem cheap (hk : m.Here k) (j : Year.Rank) : m.z.dues ≤ k.cheap j := by
  have hn : k.menu.Next m.z.menu := by
    rcases hk with rfl | rfl
    · exact h.next
    · exact .refl _
  have hf : m.z.x ≤ k.f := by
    rcases hk with rfl | rfl
    · exact h.x_limit
    · exact le_mul_of_one_le_right m.z.pos.le (by exact_mod_cast m.z.menu.one_lt_ratio.le)
  calc m.z.dues ≤ k.f * (k.menu.v 220 + 1 : ℝ) :=
         mul_le_mul hf (by exact_mod_cast hn.small _) (Nat.cast_nonneg _) k.f_pos.le
       _ ≤ k.cheap j := by eprice [k.pos]

theorem dues : m.z.dues ≤ m.y.f * m.y.menu.v 222 := by
  apply mul_le_mul h.x_limit _ (Nat.cast_nonneg _) m.y.f_pos.le
  exact_mod_cast (h.next.small _).trans (m.y.menu.lt (by decide) (by decide) (by decide))

theorem fare (hk : m.Here k) (j : Year.Rank) (l b : Bool) :
    m.z.dues ≤ k.fare j l b := by
  exact (h.cheap hk j).trans (fare_ge k j l b)

/-- Enough degrees to truncate even at the cross-year price threshold,
even with just the smaller year's `x` as a price increment.
-/
theorem coverage : 10^100 * m.z.cap ≤ m.y.x * m.y.depth := by
  have hm : m.z.cap ≤ m.y.f * (m.y.menu.ratio + 1 : ℝ) * (m.y.menu.v 241 + 1 : ℝ) :=
    mul_le_mul
      (mul_le_mul h.x_limit (by exact_mod_cast h.next.small _) (Nat.cast_nonneg _) m.y.f_pos.le)
      (by exact_mod_cast h.next.small _) (Nat.cast_nonneg _)
      (mul_nonneg m.y.f_pos.le (by positivity))
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans (by eprice [m.y.pos])

end OK
end Mileage

/-! ## Global width and price budgets -/

namespace Meter

variable (p : Meter)

/-- Allowance for various width fees, e.g. in seed emissions. -/
def tax : ℝ :=
  if p.narrow then p.m.z.x * c 155.1 else p.m.z.x * c 191.1

theorem w_min : p.m.z.x * c 154 ≤ p.w := by
  unfold w
  split
  · exact le_rfl
  · eprice [p.m.z.pos]

theorem w_ow : 10^100 * p.w ≤ p.ow := by
  unfold w ow
  split <;> eprice [p.m.z.pos]

theorem ow_tax : 10^100 * p.ow ≤ p.tax := by
  unfold ow tax
  split <;> eprice [p.m.z.pos]

theorem tax_spin : 10^100 * p.tax ≤ p.m.z.spin := by
  unfold tax
  split <;> eprice [p.m.z.pos]

theorem spin_reserve : 10^100 * p.m.z.spin ≤ p.m.z.reserve := by
  eprice [p.m.z.pos]

theorem reserve_dues : 10^100 * p.m.z.reserve ≤ p.m.z.dues := by
  eprice [p.m.z.pos]

theorem dues_cap : 10^100 * p.m.z.dues ≤ p.m.z.cap := by
  eprice [p.m.z.pos]

omit [Request] [Design] [Forecast] in
private theorem chain {x y : ℝ} (h : 0 ≤ x) (k : 10^100 * x ≤ y) : x ≤ y :=
  (le_mul_of_one_le_left h (by norm_num)).trans k

theorem w_pos : 0 < p.w := lt_of_lt_of_le (by eprice [p.m.z.pos]) p.w_min

theorem w_le : p.w ≤ p.ow := chain p.w_pos.le p.w_ow
theorem ow_pos : 0 < p.ow := p.w_pos.trans_le p.w_le

theorem ow_le : p.ow ≤ p.tax := chain p.ow_pos.le p.ow_tax
theorem tax_pos : 0 < p.tax := p.ow_pos.trans_le p.ow_le

theorem tax_le : p.tax ≤ p.m.z.spin := chain p.tax_pos.le p.tax_spin
theorem spin_pos : 0 < p.m.z.spin := p.tax_pos.trans_le p.tax_le

theorem spin_le : p.m.z.spin ≤ p.m.z.reserve := chain p.spin_pos.le p.spin_reserve
theorem reserve_pos : 0 < p.m.z.reserve := p.spin_pos.trans_le p.spin_le

theorem reserve_le : p.m.z.reserve ≤ p.m.z.dues := chain p.reserve_pos.le p.reserve_dues
theorem dues_pos : 0 < p.m.z.dues := p.reserve_pos.trans_le p.reserve_le

theorem dues_le : p.m.z.dues ≤ p.m.z.cap := chain p.dues_pos.le p.dues_cap
theorem cap_pos : 0 < p.m.z.cap := p.dues_pos.trans_le p.dues_le

theorem net_pos : 0 < p.m.z.netDues :=
  mul_pos (by norm_num) p.dues_pos

theorem net_le : p.m.z.netDues ≤ p.m.z.dues :=
  mul_le_of_le_one_left p.dues_pos.le (by norm_num)

variable {p} {k : Year}

namespace OK

variable (h : p.OK)
include h

theorem gain_pos : 0 < p.gain := h.toll.η_pos.trans_eq h.toll.η

theorem gain_charge : p.gain ≤ p.t.charge :=
  h.toll.η.symm.le.trans h.toll.η_le

theorem shelf_min (hk : p.m.Here k) (a : Year.Page) (i : ℕ) :
    10^100 * p.t.charge ≤ k.width a i := by
  apply le_trans _ (k.width_bounds a i).1
  eprice [h.toll.charge_max, (h.mileage.x_bounds hk).1, k.pos]

theorem shelf_max (hk : p.m.Here k) (a : Year.Page) (i : ℕ) :
    10^100 * k.width a i ≤ p.w := by
  apply le_trans _ p.w_min
  eprice [(k.width_bounds a i).2, (h.mileage.x_bounds hk).2, k.pos]

theorem charge_shelf (hk : p.m.Here k) (a : Year.Page) (i : ℕ) :
    p.t.charge ≤ k.width a i := chain h.toll.charge_pos.le (h.shelf_min hk a i)

theorem shelf_w (hk : p.m.Here k) (a : Year.Page) (i : ℕ) :
    k.width a i ≤ p.w := chain (k.width_pos a i).le (h.shelf_max hk a i)

theorem x_w : p.m.y.x ≤ p.w :=
  h.mileage.x_mono.trans (le_trans (by eprice [p.m.z.pos]) p.w_min)

theorem gain_w : 10^100 * p.gain ≤ p.w :=
  le_trans (by eprice [p.m.y.pos, h.mileage.x_mono]) p.w_min

theorem through_cost {n : ℕ} (hn : p.m.y.depth ≤ n) : p.m.z.cap ≤ p.m.z.spin * n :=
  (chain p.cap_pos.le h.mileage.coverage).trans <|
    mul_le_mul (h.x_w.trans (p.w_le.trans (p.ow_le.trans p.tax_le))) (by exact_mod_cast hn)
      (Nat.cast_nonneg _) p.spin_pos.le

end OK

/-- Dues per degree suffice to fund spin plus some reserves. -/
theorem dues_n (p : Meter) {n : ℕ} (hn : 0 < n) :
    p.m.z.spin * n + 2 * p.m.z.reserve ≤ n * p.m.z.netDues - p.w := by
  have hw : p.w ≤ p.m.z.reserve := p.w_le.trans (p.ow_le.trans (p.tax_le.trans p.spin_le))
  have hd : p.m.z.spin + 3 * p.m.z.reserve ≤ p.m.z.netDues := by
    rw [Year.netDues]
    linarith only [p.spin_le, p.reserve_dues, p.reserve_pos]
  have hr : p.m.z.reserve ≤ n * p.m.z.reserve :=
    le_mul_of_one_le_left p.reserve_pos.le (by exact_mod_cast hn)
  linarith only [hw, hr, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]

end Meter

theorem Mileage.Long.separates {m : Mileage} (h : m.Long) (a b : Year.Page) (i j : ℕ) :
    m.y.width a i ≤ m.z.width b j := by
  apply (m.y.width_bounds a i).2.le.trans
  apply le_trans _ (m.z.width_bounds b j).1
  rw [Year.B0, h.2]
  eprice [m.y.pos]

/-! ## Number of fees

Allow four ordinary palettes per cell (two wings in each of two years),
plus extra colors. Even spending a conditioning fee per unit of ticket
mass is affordable. For use with `K.DSL`: bound `n` by `Ticket.mass_le`.
-/

/-- Can pay twice per unit and one extra fee. -/
theorem fee_count (y : Year) {n : ℕ} (hn : n ≤ c 51 * (2 * y.depth)) :
    (1 + 2 * n : ℝ) ≤ y.menu.v 242 := by
  eprice [hn]

theorem Meter.OK.offset {p : Meter} (h : p.OK) {n : ℕ} (hn : n ≤ c 51 * (2 * p.m.y.depth)) :
    p.u + p.t.fee * (1 + 2 * n) ≤ p.t.cap :=
  le_trans (by gcongr; exact h.toll.fee_nonneg; exact fee_count _ hn) h.toll.finish

theorem conditioning (y : Year) {n : ℕ} (hn : n ≤ c 51 * (2 * y.depth)) :
    2 * y.η * n + 2 * y.η ≤ y.x / y.menu.v 244.81 := by
  eprice [fee_count _ hn, y.pos]

end Counter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
