module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Harbor

/-!
# The gate corridor (ADS dann, F.D9, D11)

At the exit step we thread assigned phases through the chamber between
the two depth thresholds in `lane`. We use a mask supported in the
slightly larger `bar`; this lets us exploit good prices known there for
the increments, without needing the same prices globally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]

variable (b : Book)

abbrev startBar := 0.1e-16 * b.dial.Ldiam
abbrev startLane := 0.5e-16 * b.dial.Ldiam

abbrev exitDo := 10 * b.dial.Odiam
abbrev surround := 11 * b.dial.Odiam

def lane : Set (KV 4) :=
  {X | Fuzzy (startLane b) (b.ann.level X) ∧
    Fuzzy (b.ann.level X) (exitDo b) ∧ b.dial.Admit b.ann 608 X}

def bar : Set (KV 4) :=
  {X | Fuzzy (startBar b) (b.ann.level X) ∧
    Fuzzy (b.ann.level X) (surround b) ∧ b.dial.Admit b.ann 605 X}

def balcony (p : KV 4) : Prop :=
  Fuzzy (startLane b) (p 2) ∧ Fuzzy (p 2) (exitDo b) ∧ b.dial.Ap b.ann 608 (p 3)

/-! ## Markers -/

theorem res_near :
    1e-25 * b.dial.Ldiam = K.real 1e-39 * b.δ^2 := by
  rw [real_scientific, Dial.Ldiam, ← mul_assoc]; norm_num

theorem bar_near :
    startBar b = K.real 1e-31 * b.δ^2 := by
  rw [real_scientific, startBar, Dial.Ldiam, ← mul_assoc]; norm_num

theorem lane_near :
    startLane b = K.real 5e-31 * b.δ^2 := by
  rw [real_scientific, startLane, Dial.Ldiam, ← mul_assoc]; norm_num

theorem porch_near :
    11 * b.dial.Ldiam = K.real 11e-14 * b.δ^2 := by
  rw [real_scientific, Dial.Ldiam, ← mul_assoc]; norm_num

theorem solo_near :
    1e-5 * b.δ^2 = K.real 1e-5 * b.δ^2 := by
  rw [real_scientific]

theorem bound_near :
    2 * b.dial.Odiam = K.real 2 * b.δ^2 := by
  rw [map_ofNat]

theorem end_near :
    exitDo b = K.real 10 * b.δ^2 := by
  rw [map_ofNat]

theorem outer_near :
    surround b = K.real 11 * b.δ^2 := by
  rw [map_ofNat]

theorem res_floor : Gap b (1e-25 * b.dial.Ldiam) (floor b) := by
  rw [res_near, floor_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem floor_bar : Gap b (floor b) (startBar b) := by
  rw [floor_near, bar_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem bar_lane : Gap b (startBar b) (startLane b) := by
  rw [bar_near, lane_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem lane_porch : Gap b (startLane b) (11 * b.dial.Ldiam) := by
  rw [lane_near, porch_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem porch_solo : Gap b (11 * b.dial.Ldiam) (1e-5 * b.δ^2) := by
  rw [porch_near, solo_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem solo_bound : Gap b (1e-5 * b.δ^2) (2 * b.dial.Odiam) := by
  rw [solo_near, bound_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem bound_end : Gap b (2 * b.dial.Odiam) (exitDo b) := by
  rw [bound_near, end_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem end_outer : Gap b (exitDo b) (surround b) := by
  rw [end_near, outer_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem res_lane : Gap b (1e-25 * b.dial.Ldiam) (startLane b) :=
  (res_floor b).trans ((floor_bar b).trans (bar_lane b))

theorem porch_end : Gap b (11 * b.dial.Ldiam) (exitDo b) :=
  (porch_solo b).trans ((solo_bound b).trans (bound_end b))

/-! ## Corridor geometry -/

theorem lane_bar : lane b ⊆ bar b :=
  fun _ h => ⟨h.1.trans_left (bar_lane b).lt.le, h.2.1.trans_right (end_outer b).lt.le,
    h.2.2.mono b.yr.nextScale.Δ_pos.le (by norm_num)⟩

variable {b} {a : Atlas b} {X Y p : KV 4}

theorem bar_mark (h : X ∈ bar b) : Mark b (b.ann.level X) :=
  span (bar_lane b).left (end_outer b).right h.1 h.2.1

theorem lane_mark (h : X ∈ lane b) : Mark b (b.ann.level X) :=
  bar_mark (lane_bar b h)

theorem balcony_mark (h : balcony b p) : Mark b (p 2) :=
  span (bar_lane b).right (end_outer b).left h.1 h.2.1

theorem lane_halo (h : X ∈ lane b) :
    Fuzzy |b.ann.level X| (2 * b.dial.Hdiam) := by
  have m := lane_mark h
  rw [abs_of_pos m.pos, two_mul]
  exact .of_le (m.le_H.le.trans (le_add_of_nonneg_right b.yr.nextScale.Hdiam_pos.le))

theorem lane_width (s : Shelter a) (h : X ∈ lane b) :
    disc (Shelter.radius b) X ⊆ lane b :=
  fun _ d => ⟨s.lower_width (bar_lane b).right.cost.low h.1 d,
    s.upper_width (end_outer b).left.cost.low h.2.1 d,
    s.admit_of_near (lane_mark h).earn.price h.2.2 d⟩

theorem lane_plate (s : Shelter a) (w : Price (101 * b.d) (Y - X)) :
    X ∈ lane b → Y ∈ lane b :=
  fun h => lane_width s h (w.high (by linarith only [d_pos b, s.radius_bound]))

theorem balcony_lane (s : Shelter a) (h : balcony b p) :
    b.ann.pocketChart p ∈ lane b := by
  have P := (balcony_mark h).earn.price
  simp only [lane, Set.mem_ofPred_eq, s.chart_level P, Dial.admit_pocket s.regular (s.pocket P)]
  exact h

theorem bar_fund (s : Shelter a) : bar b ⊆ fund a := by
  have g : Gap b (surround b) (a.depth (-1)) := by
    rw [outer_near, ← map_one K.real, ← map_neg]
    exact s.near_day (by norm_num) (by linarith)
  exact fun _ h => ⟨h.1.trans_left (floor_bar b).lt.le, h.2.1.trans_right g.lt.le,
    h.2.2.mono b.yr.nextScale.Δ_pos.le (by norm_num)⟩

theorem porch_lane
    (lo : Fuzzy (startLane b) (b.ann.level X)) (hi : Fuzzy (b.ann.level X) (11 * b.dial.Ldiam))
    (ap : b.dial.Admit b.ann 610 X) :
    X ∈ lane b ∧ |b.ann.level X| ≤ 1e-5 * b.δ^2 := by
  have h : X ∈ lane b :=
    ⟨lo, hi.trans_right (porch_end b).lt.le, ap.mono b.yr.nextScale.Δ_pos.le (by norm_num)⟩
  rw [abs_of_pos (lane_mark h).pos]
  exact ⟨h, ((porch_solo b).below hi).le⟩

end

open ZoomCalc Engine Engine.Kiln Place

variable [Request] [Design] [Forecast] [E.Size] [Socket]

section
variable [Zoom]

abbrev J (b : Book) := Rung.steps b.page
abbrev wage (b : Book) := Age.wage (J b) true

variable {b : Book}

def forecast (o : Office b) (u : Packet b.page) : Page b :=
  start o (.mac none) .bare (u.spill o.oracle.venue)

omit [Socket] [E.Size] in
theorem running (b : Book) : Running b (wage b) :=
  ⟨Age.wage_valid (Rung.steps_pos _) le_rfl _, by simp [wage, Age.wage, Age.late]⟩

/-! ## Comparison -/

/-- A record at the last payment with a forecast.
In `bar`, u costs already on the fresh slots; its *violating*
part costs over order-many payments; the error relative to
the shadow is even more expensive. -/
structure Input (o : Office b) (Y : Page b) (u : Packet b.page) : Prop where
  legal : Legal o (wage b) Y
  cabin : Cabin o (wage b) u
  met : u.Met (o.hearth (wage b))
  ret : keep .ret u = u
  price : Price (b.f * b.page.v 224.4) u
  off {X} : X ∈ bar b → Here X (b.pay (J b) (Rung.order + 0.1)) (off o u)
  fresh {X} : X ∈ bar b → Here X (b.pay (J b) (1 - 0.1/Rung.order)) (keep (.fresh (J b)) u)
  fit {X} : X ∈ bar b → Here X (b.pay (J b) (Rung.order + 3))
    (total (forecast o u) - total (shadow o Y))

/-- Expensive violations near the exit; furthermore, throughout
the corridor, toggling to/from bare has only expensive effects
on the optical jet's axial variation. -/
structure Pass (z : Slip) (o : Office b) (Y : Page b) : Prop where
  entry : Ark.Porch z o (total Y)
  toll (p) : balcony b p → ∀ a c,
    let D := axis o .full Y - axis o .bare (shadow o Y)
    Price (b.pay (J b) (Rung.order + 1)) (D (a+Pi.single 1 c) p - D a p)

end

/-- The exit gate test. -/
class Theory [Charter] : Prop where
  leave [Zoom] {i z o Y u} : Badge i z o → Input o Y u → Pass z o Y

export Theory (leave)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit
