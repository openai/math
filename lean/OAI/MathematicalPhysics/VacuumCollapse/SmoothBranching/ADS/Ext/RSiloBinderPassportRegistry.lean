module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoVintage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Registering tickets for short-chord geometry

The short-chord layers next to the quiet annulus are assigned just using
the ticket: they needn't know the nominated metric away from this zone.
Here we verify their input data for all three uses (including the advance
plans).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Desk
open D.Geo (Vintage)
open Silo

variable [Request] [Design] [Forecast]

section
variable [Zoom]

def Silo.Ticket.vintage (t : Ticket) : Vintage where
  hall := t.hall
  slip := t.slip
  hallRaw := t.print.hall
  yearRaw := t.print.year

/-- A standard quiet zone. -/
abbrev Silo.Passport.zone (v : Vintage) : Set (Fin 4 → K) :=
  {x | |v.ann.level x| ≤ 2 * v.dial.Hdiam}

end

variable [Block] [Forecast.Ready] [Bell]

namespace Calendar

variable [AlmanacTables] [Zoom] [Desk] [Compact] [Calendar]

/-- Slack in the geometry fee over the hall scales. -/
theorem annulusFee_gt {i} (hi : Run i) :
    dw * (if lane = .main then (s 790 : ℝ) else s 569) < (slip i).annulusFee := by
  change _ < xw i / _
  rcases dw_cases with e | ⟨e, he⟩
  · rw [e, zero_mul]
    exact div_pos (xw_pos i) (by eprice [])
  have := initial he
  change _ < xw i / ((menu i).v 245 : ℝ) ^ 100
  rw [e, Initial.all_first]
  have h := xw_ge 0 hi
  rw [e, pow_zero] at h
  cases l : lane <;> rw [l] at h <;>
    simp only [Lane.startWt, ite_true, ite_false, reduceCtorEq] at * <;>
    eprice [h]

end Calendar

namespace Silo

open Calendar

variable [Aperture] [Vista]

section
variable [AlmanacTables] [Zoom] [Desk] [Compact] [Calendar]
variable {i : ℤ} {t : Ticket} {ve : Cloth K}

omit [Forecast.Ready] [Compact] in
theorem Edition.reads_dial (e : Edition i t ve) : Reads t.slip.dial t.print.year.dial := by
  apply t.slip.reads_dial e.date.age e.date.oldPage <;> rw [e.slip]
  · filter_upwards [e.year, year_X i] with j h k
    rw [h]; exact k
  · filter_upwards [e.year, year_oldX i] with j h k
    rw [h]; exact k

theorem Edition.fresh (e : Edition i t ve) (hi : Run i) (c : Conditions t.hall)
    (hr : t.hall.ann.Regular t.slip.annulusFee)
    (ho : t.hall.ann.orient = if t.hall.lane = .main then -1 else 1) :
    t.vintage.Fresh where
  seq := by
    change t.slip.Sequence
    rw [e.slip]
    have h := cut hi
    exact ⟨h.page,h.old_pos,h.rate⟩
  regular := hr
  orient := ho
  mz_int := c.coins.mz_int
  mz_pos := c.coins.mz.pos
  mz := by
    change Price (-t.slip.annulusFee) t.hall.mz
    rw [e.slip]
    apply c.coins.mz.price.mono
    have h := annulusFee_gt hi
    have w := dw_nonneg
    let z := (if Calendar.lane = .main then (s 790 : ℝ) else s 569)
    have k : (s 400 : ℝ) * 1.5 ≤ z := by unfold z; split <;> eprice []
    refine (neg_le_neg h.le).trans ?_
    change -(dw * z) ≤ _
    split
    · have : 0 ≤ z := le_trans (by positivity) k
      exact neg_nonpos.mpr (mul_nonneg w this)
    · rw [mul_assoc]
      exact neg_le_neg (mul_le_mul_of_nonneg_left k w)
  leaflet := by
    change t.slip.leaflet.Good t.slip.year
    rw [e.slip]
    exact ⟨rfl,(c.margin hi).X_pos,(c.margin hi).X_exact⟩
  ann := e.link.ann
  lane := e.link.lane
  mz_reads := e.link.mz
  dial := e.reads_dial
  raw := e.date.leaflet

end

namespace Passport

open T.Glide

variable [Early]

theorem fresh_dawn [AirTheory] [Early.Safe] : dawnTicket.vintage.Fresh := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  refine Edition.fresh AirTheory.ticket today AirTheory.dawn
    (Early.Safe.regular.mono ?_) (Early.Safe.orient.trans (ite_eq_left rfl).symm)
  change _ ≤ (Dawn.slip .main).annulusFee
  rw [Slip.annulusFee, Dawn.x_eq, Dawn.page_eq]
  dsimp only [Lane.startWt]
  eprice []

variable [AlmanacTables] [Script] [FrontTheory] [Safe]
  [Zoom] [Desk] [Compact] [Scenario]

theorem fresh_now : nowTicket.vintage.Fresh :=
  letI := Scenario.calendar
  Edition.fresh FrontTheory.now today FrontTheory.conditions
    (Safe.holds.regular 0 today) Safe.holds.orient

theorem fresh_next : nextTicket.vintage.Fresh :=
  letI := Scenario.calendar
  have h : Run 1 := run (by decide)
  Edition.fresh FrontTheory.next h FrontTheory.conditions
    (Safe.holds.regular 1 h) Safe.holds.orient

end Passport
end Silo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
