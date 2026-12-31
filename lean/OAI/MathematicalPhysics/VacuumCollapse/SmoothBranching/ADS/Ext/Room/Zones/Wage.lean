module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Rate card for chamber motions

The aperture attach sweep widths in ADS `rattach` need not be
round. Movement in one direction may be dominated by leakage
from the previous generation. The active generation also requests
some movements necessary to march along wave families. We work
with several motions and calibrate the rates at which to allow
them.

Here are the rates, specialized to each calendar year (main), to
use with `Face`, `Chamber`, etc. We also give length budgets; in
particular, the main motion rates in the chamber are cheaper than
the available length exponent in the radial solves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open Ultra ZoomCalc

open Stage Desk

namespace Wage

variable [Request] [Design] [Forecast] [Block]

/-- Quiet charges. -/
abbrev step (y : Year) : ℝ := y.x / y.menu.v 244.45

/-- Sliding quiet width. -/
abbrev quiet (y : Year) (i : ℕ) : ℝ :=
  y.x / y.menu.v 243.95 + i * (y.x / y.menu.v 244.3)

/-- Fine angular and axial motion for the polar launch chamber. -/
abbrev polar : ℝ := s 275

/-- Dome motion for the wider launch chamber. -/
abbrev dome : ℝ := T.sVal + s 267

/-- Motion for the lower polar chamber, before erasing shoulders there. -/
abbrev basement : ℝ := T.sVal + s 289

variable [Zoom]

abbrev Wx (y : Slip) : ℝ := y.x * c 99.94

def fee (y : Slip) : ℝ :=
  y.x / ((s 801 : ℝ) + y.page.v 245)^1000

abbrev sp (d : ℝ) : ℝ := d * T.sVal

/-- Upper motion, wide shoulder sweep (A). -/
abbrev wide (d : ℝ) : ℝ := d * (T.sVal + s 272.5)

/-- Upper motion, narrow shoulder sweep (B), latest year `z`. -/
abbrev upper (d : ℝ) (z : Slip) : ℝ := max (wide d) (4 * z.fee.wide)

abbrev floorT (d : ℝ) : ℝ := d * (T.sVal + s 296)

/-- Lower motion (C), current year `y`. -/
def lower (d : ℝ) (y : Slip) : ℝ :=
  if y.age = 0 then floorT d else max (floorT d) (y.old * c 81)

/-- Breeze (A), current year. -/
abbrev palm (d : ℝ) (y : Slip) : ℝ :=
  if y.age.val ≤ 20 then d * s 372 else 0.000001 * y.fee.wide

/-- Lengths. -/
abbrev wideLen (d : ℝ) (y : Slip) : ℝ := sp d + y.fee.past
abbrev upperLen (d : ℝ) (y : Slip) : ℝ := sp d + y.fee.narrow
abbrev lowerLen (d : ℝ) (y : Slip) : ℝ := sp d + y.fee.pole

/-- Single-year calendar inputs. `d` measures the price of scale. -/
structure Card (d : ℝ) (y : Slip) : Prop
    extends y.Tailored, y.Patterns d where
  mild_lb (h : y.age.val ≤ 19) : s 273 ≤ y.fee.past
  mild_x (h : y.age.val ≤ 19) : y.x ≤ s 801

structure Credits (d : ℝ) (y z : Slip) : Prop where
  current : Card d y
  latest : Card d z
  cases : y = z ∨ y.Interlace z

/-- Plug-in length and scale comparisons (for Face, Skein). -/
structure Fits (d : ℝ) (y : Slip) (T len : ℝ) : Prop where
  pace : sp d ≤ T
  length : T < len
  width : T + sp d ≤ Wx y
  pays : 0 < fee y ∧ T + 100000 * fee y ≤ len
  length_le : len ≤ Wx y

/-- Margins for further comparisons. -/
structure Clearance (d : ℝ) (y z : Slip) : Prop where
  past : d * s 273 ≤ y.fee.past
  small : 1000000000 * fee y ≤ y.fee.past
  age (h : y.age = 0) :
    d = 1 ∧ 0 < polar ∧ polar ≤ dome ∧ dome ≤ wide d ∧
    upper d z = wide d ∧
    basement ≤ lower d y ∧ lower d y = floorT d
  single :
    sp d ≤ wide d ∧ wide d ≤ upper d z ∧ wide d ≤ floorT d ∧ floorT d ≤ lower d y
  bound : sp d ≤ y.x ∧ wideLen d y ≤ y.x ∧
    palm d y ≤ y.x ∧
    upperLen d y ≤ y.x ∧ lowerLen d y ≤ y.x
  newest :
    z.fee.wide ≤ y.x ∧ z.fee.narrow ≤ y.x ∧ z.fee.deep ≤ y.x ∧
    z.fee.finer ≤ y.x ∧ z.fee.pole ≤ y.x * c 84 ∧
    z.fee.twin ≤ y.x * c 84

structure Reckoned (d : ℝ) (y z : Slip) : Prop where
  free : 0 < fee y
  spin : 0 ≤ sp d
  A : Fits d y (wide d) (wideLen d y)
  B : Fits d y (upper d z) (upperLen d y)
  C : Fits d y (lower d y) (lowerLen d y)
  palm_pos : 0 < palm d y
  palm_width : palm d y + sp d ≤ Wx y
  duel (h : y.age = 0) : Fits d y (upper d z) (wideLen d y)
  nest : wide d ≤ upper d z
  stepB : upper d y ≤ upper d z
  stepC : lower d y ≤ lower d z
  clearance : Clearance d y z

end Wage

open Wage

class WageTheory : Prop where
  card : ∀ [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar]
    [Bell] [AlmanacTables] [Compact] [Forecast.Ready], Calendar.lane = .main →
    ∀ {i}, Calendar.Run i → Card Calendar.dw (Calendar.slip i)
  dawn : ∀ [Request] [Design] [Forecast] [Block] [Bell] [Forecast.Ready],
    Card 1 (Dawn.slip .main)
  reckoned : ∀ [Request] [Design] [Forecast] [Block] [Zoom] {d y z},
    Credits d y z → Reckoned d y z

namespace Wage

variable [Request] [Design] [Forecast] [Block]

section
variable [Forecast.Ready] [Bell]

open Calendar in
theorem card [Zoom] [Desk] [Calendar] [AlmanacTables] [Compact]
    (l : Calendar.lane = .main) {i} (hi : Run i) : Card dw (slip i) where
  toTailored := tailored l hi
  toPatterns := patterns l hi
  mild_lb h := by
    rw [past_fee]
    apply (wide_mild_band l (hi.mono (by omega)) (by have := yr_past hi; omega)).1
  mild_x h := by
    have e : yr i ≤ 19 := by have := yr_age hi; omega
    have a := yr_early hi.next (by omega)
    have := Calendar.initial a
    have b := (xw_small l i ((yr_ev hi.next).mono (by intro _ h; omega))).2
    unfold mw at b
    rw [dw_early a, Initial.all_first] at b
    change xw i ≤ _
    eprice [b]

open Dawn in
theorem dawn : Card 1 (slip .main) := by
  let := desk .main
  let := calendar .main
  let := AlmanacTables.dummy
  have e : (Calendar.slip 0).age = 0 := age .main
  rw [← Calendar.dw_early (Calendar.today.early (e ▸ by decide))]
  exact card rfl Calendar.today

end

variable [Zoom] {d : ℝ} {y z : Slip}

namespace Card

variable (h : Card d y)
include h

theorem nonneg : 0 ≤ d := by
  rcases h.d_cases with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem startup (hy : y.age.val ≤ 20) : d = 1 := by
  rcases h.d_cases with ⟨-, h⟩ | ⟨rfl, -⟩ <;> [omega; rfl]

/-- Even the preceding frequency dwarfs the spin price. -/
theorem preceding : d * s 790 < y.old := by
  refine h.x_base.trans ?_
  rw [h.rate, div_lt_iff₀ (by eprice [])]
  apply mul_lt_mul_of_pos_left _ h.old_pos
  refine (Nat.cast_le.mpr (h.page.le _)).trans_lt ?_
  eprice []

theorem past : d * s 273 ≤ y.fee.past := by
  rcases le_or_gt y.age.val 19 with hy|hy
  · rw [h.startup (by omega), one_mul]
    exact h.mild_lb hy
  · refine le_trans ?_ (h.x_base.le.trans ?_)
    · exact mul_le_mul_of_nonneg_left (by eprice []) h.nonneg
    · eprice [h.past_steep hy, y.pos]

omit h in
theorem fee_pos (y : Slip) : 0 < fee y :=
  div_pos y.pos (pow_pos (add_pos (by eprice []) (by eprice [])) _)

theorem small : 1000000000 * fee y ≤ y.fee.past := by
  have p : 0 < (s 801 : ℝ) := by eprice []
  have q : 0 < (y.page.v 245 : ℝ) := by eprice []
  unfold fee
  rcases le_or_gt y.age.val 19 with hy|hy
  · calc
      _ ≤ 1000000000 * (y.x / (s 801 : ℝ)^1000) := by
        have := y.pos
        gcongr
        exact le_add_of_nonneg_right q.le
      _ ≤ y.fee.past := by eprice [h.mild_lb hy, h.mild_x hy]
  · calc
      _ ≤ 1000000000 * (y.x / (y.page.v 245 : ℝ)^1000) := by
        have := y.pos
        gcongr
        exact le_add_of_nonneg_left p.le
      _ ≤ y.fee.past := by eprice [h.past_steep hy, y.pos]

theorem motion :
    0 ≤ sp d ∧ sp d ≤ wide d ∧ wide d ≤ floorT d := by
  eprice [h.nonneg]

omit h in
theorem lower_floor : floorT d ≤ lower d y := by
  unfold lower
  split
  · exact le_rfl
  · exact le_max_left ..

theorem order :
    0 < y.fee.past ∧ y.fee.past ≤ y.fee.wide ∧ y.fee.wide ≤ y.fee.narrow ∧
    y.fee.narrow ≤ y.fee.pole := by
  eprice [h.past_pos, h.past_wide, h.wide_narrow, h.narrow_pole]

theorem palm_spec : 0 < palm d y ∧ palm d y ≤ y.x := by
  unfold palm
  split
  · rename_i e
    eprice [h.startup e, h.preceding, h.old_mul]
  · eprice [h.pole_upper, h.old_pos, h.old_mul, h.order]

theorem bound :
    sp d ≤ y.x ∧ wideLen d y ≤ y.x ∧
    upperLen d y ≤ y.x ∧ lowerLen d y ≤ y.x := by
  have b : y.fee.pole ≤ y.x / 2 := by
    eprice [h.pole_upper, h.old_pos, h.old_mul]
  have a : sp d ≤ y.x / 2 := by
    eprice [h.preceding, h.old_mul, h.nonneg]
  obtain ⟨-,p,w,n⟩ := h.order
  have from_pole {s} (hs : s ≤ y.fee.pole) : sp d + s ≤ y.x :=
    (add_le_add a (hs.trans b)).trans_eq (add_halves _)
  exact ⟨a.trans (half_lt_self y.pos).le, from_pole (p.trans (w.trans n)),
    from_pole n, from_pole le_rfl⟩

end Card

namespace Credits
variable (h : Credits d y z)
include h

theorem age (a : y.age = 0) :
    d = 1 ∧ 0 < polar ∧ polar ≤ dome ∧ dome ≤ wide d ∧
    upper d z = wide d ∧
    basement ≤ lower d y ∧ lower d y = floorT d := by
  have hy : y.age.val = 0 := by rw [a]; rfl
  have hz : z.age.val ≤ 18 := by
    rcases h.cases with rfl|e
    · omega
    have := e.age
    omega
  have hw := h.latest.toPatterns.wide_mild hz
  rw [h.current.startup (by omega), lower, ite_eq_left a]
  unfold upper
  rw [max_eq_left (by eprice [hw])]
  eprice []

theorem next :
    z.old ≤ y.x ∧ z.fee.twin ≤ y.x * c 84 := by
  rcases h.cases with rfl|e
  · eprice [h.latest.old_pos, h.latest.old_mul, h.latest.twin_upper]
  · rw [h.latest.twin_after e.toSendsTo.age_ne_zero, e.old]
    eprice [y.pos]

theorem narrow : z.fee.wide * Calendar.margin < y.fee.narrow := by
  rcases h.cases with rfl|e
  · exact h.latest.wide_narrow
  · exact e.wide_narrow

theorem stepB : upper d y ≤ upper d z := by
  rcases h.cases with rfl|e
  · exact le_rfl
  · apply max_le_max_left
    gcongr
    rw [← e.past_fee]
    exact h.latest.order.2.1

theorem stepC : lower d y ≤ lower d z := by
  rcases h.cases with rfl|e
  · exact le_rfl
  · rw [lower, lower, ite_eq_right e.toSendsTo.age_ne_zero]
    split
    · exact le_max_left ..
    · apply max_le_max_left
      rw [e.old]
      eprice [h.current.old_pos, h.current.old_mul]

theorem clearance : Clearance d y z where
  past := h.current.past
  small := h.current.small
  age := h.age
  single :=
    ⟨h.current.motion.2.1, le_max_left .., h.current.motion.2.2, Card.lower_floor⟩
  bound := by
    obtain ⟨a,b,e⟩ := h.current.bound
    exact ⟨a,b,h.current.palm_spec.2,e⟩
  newest := by
    have hz := h.latest.toTailored
    obtain ⟨a,b⟩ := h.next
    have hw : z.fee.pole ≤ y.x * c 84 := by eprice [hz.pole_upper, a]
    have g :
        z.fee.narrow ≤ y.x ∧ z.fee.deep ≤ y.x ∧ z.fee.finer ≤ y.x := by
      eprice [hz.old_pos, hz.narrow_deep, hz.deep_finer, hz.finer_old, a]
    exact ⟨h.latest.order.2.2.1.trans g.1, g.1, g.2.1, g.2.2, hw,b⟩

private theorem slackA : wide d + y.fee.past/2 ≤ wideLen d y := by
  eprice [h.current.past, h.current.nonneg]

private theorem slackB : upper d z + y.fee.past/2 ≤ upperLen d y := by
  unfold upper
  rw [← max_add_add_right, max_le_iff]
  have a : y.fee.past ≤ y.fee.narrow :=
    h.current.order.2.1.trans h.current.order.2.2.1
  constructor
  · exact h.slackA.trans (add_le_add le_rfl a)
  · eprice [h.narrow, h.latest.wide_pos, h.current.motion.1, a]

private theorem slackC : lower d y + y.fee.past/2 ≤ lowerLen d y := by
  have a : y.fee.past ≤ y.fee.pole := by
    obtain ⟨-,a,b,c⟩ := h.current.order
    exact a.trans (b.trans c)
  have b : d * s 299 ≤ y.fee.pole := by
    by_cases e : y.age = 0
    · rw [h.current.pole_first e, h.current.startup (by rw [e]; decide), one_mul]
    · rw [h.current.pole_after e]
      eprice [h.current.preceding, h.current.nonneg]
  have f : floorT d + y.fee.past/2 ≤ lowerLen d y := by
    eprice [h.current.nonneg, a, b]
  unfold lower
  split
  · exact f
  · rename_i e
    rw [← max_add_add_right, max_le_iff]
    refine ⟨f,?_⟩
    eprice [a, h.current.pole_after e, h.current.old_pos, h.current.motion.1]

private theorem width {t} (a : t ≤ y.x) : t + sp d ≤ Wx y := by
  eprice [y.pos, a, h.current.bound.1]

private theorem fits {t len} (a : sp d ≤ t) (b : t + y.fee.past/2 ≤ len)
    (c : len ≤ y.x) : Fits d y t len := by
  have e : t < len := by linarith only [b, h.current.past_pos]
  have hp := Card.fee_pos y
  exact {
    pace := a
    length := e
    width := h.width (e.le.trans c)
    pays := by
      have hh := h.current.small
      generalize fee y = f at hh hp ⊢
      exact ⟨hp, by linarith only [hp, b, hh]⟩
    length_le := by eprice [y.pos, c]
  }

theorem reckoned : Reckoned d y z := by
  obtain ⟨aw,wu,wf,fl⟩ := h.clearance.single
  obtain ⟨-,sa,sb,sc⟩ := h.current.bound
  have a := h.fits aw h.slackA sa
  exact {
    free := Card.fee_pos y
    spin := h.current.motion.1
    A := a
    B := h.fits (aw.trans wu) h.slackB sb
    C := h.fits (aw.trans (wf.trans fl)) h.slackC sc
    palm_pos := h.current.palm_spec.1
    palm_width := h.width h.current.palm_spec.2
    duel e := by rw [(h.age e).2.2.2.2.1]; exact a
    nest := wu
    stepB := h.stepB
    stepC := h.stepC
    clearance := h.clearance
  }

end Credits
end Wage

theorem wageTheory : WageTheory where
  card := Wage.card
  dawn := Wage.dawn
  reckoned := Wage.Credits.reckoned

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Zones.wageTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
