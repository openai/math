module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomStationLow

/-!
# Starting field on the upper side

Beyond the screened boundary, take the global outer solution brought
back along its clocks. From this starting field we will run the upper
renewal of ADS `rattach`. Extend harmlessly outside the needed region,
using the same outer taper as for the stationary twin fields.

At year zero we also shift the time argument as a function of the slow
spectator: this gives exact two-clock periodicity in the renewal without
moving the incoming year-zero state.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Stage Room Room.Station Silo Harbor

namespace Room.Sun

/-! ## Screen cutoff -/

def screen (gap : ℝ) (height : V 3 → ℝ) (x : V 4) : ℝ :=
  let r := Ax.srad x
  let dir := r⁻¹ • sp x
  Ground.shutter r * Real.smoothTransition
    ((r - (3 + height dir + 16 * gap)) / (4 * gap))

def screenK [Zoom] (gap : K) (height : KV 3 → K) (x : KV 4) : K :=
  let r := AxK.srad x
  Ground.kshutter r * K.smoothTransition
    ((r - (3 + height (AxK.sdir x) + 16 * gap)) / (4 * gap))

namespace screenK

open AxK
variable [Zoom] {g : K} {h : KV 3 → K} {x : KV 4}

theorem zero_in (hg : 0 ≤ g) (hr : srad x ≤ 3 + h (sdir x) + 16 * g) :
    screenK g h x = 0 := by
  dsimp only [screenK]
  rw [K.smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (mul_nonneg (by norm_num) hg)

theorem zero_out (hr : 0.38 ≤ |srad x - 3|) : screenK g h x = 0 := by
  dsimp only [screenK, Ground.kshutter]
  rw [K.smoothTransition.zero_of_nonpos, zero_mul]
  have le : 0.38^2 ≤ (srad x - 3)^2 :=
    (pow_le_pow_left₀ (by norm_num) hr 2).trans_eq (sq_abs _)
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (by norm_num)

theorem outer (hg : 0 < g) (hr : 3 + h (sdir x) + 20 * g ≤ srad x) :
    screenK g h x = Ground.kshutter (srad x) := by
  dsimp only [screenK]
  rw [K.smoothTransition.one_of_one_le, mul_one]
  apply (le_div_iff₀ (mul_pos (by norm_num) hg)).mpr
  linarith only [hr]

theorem one (hg : 0 < g) (hr : 3 + h (sdir x) + 20 * g ≤ srad x)
    (ho : |srad x - 3| ≤ 0.36) : screenK g h x = 1 := by
  rw [outer hg hr, Ground.kshutter]
  apply K.smoothTransition.one_of_one_le
  linarith only [pow_le_pow_left₀ (abs_nonneg _) ho 2, sq_abs (srad x - 3)]

end screenK

end Room.Sun

/-! ## Starting field -/

variable [Request] [Design] [Forecast] [Block]
variable [Morn] [Shed] [Vista]

def Stage.Input.sun (p : Input) : Cloth ℝ :=
  letI : UIdx := p.world
  fun x => p.venue x + Sun.screen (d ^ width) Morn.heightR x • (Shed.g x - p.venue x)

theorem Stage.Input.sun_next (p : Input) : p.next.sun = p.sun := rfl

namespace Stage.Scenario
variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] [Bell] [AlmanacTables]

def advance (v : K) : K :=
  letI := calendar
  if (Calendar.slip 0).age = 0 then v / scenario.slow else 0

def sun (v : K) : Cloth K := fun x =>
  venue x + Sun.screenK scenario.gap scenario.height x •
    (scenario.shed (AxK.shiftT (advance v) x) - venue x)

omit [Morn] [Shed] [Vista] in
theorem advance_zero : advance 0 = 0 := by
  unfold advance
  split
  · exact zero_div _
  · rfl

theorem sun_later :
    letI := calendar
    (Calendar.slip 0).age ≠ 0 → ∀ v, sun v = sun 0 := by
  intro h v
  have hc : advance v = advance 0 := by rw [advance_zero, advance, ite_eq_right h]
  unfold sun
  rw [hc]

open AxK

theorem sun_in (hg : 0 ≤ scenario.gap) (v : K) (x : KV 4)
    (hr : srad x ≤ 3 + scenario.height (sdir x) + 16 * scenario.gap) :
    sun v x = venue x := by
  unfold sun
  rw [Sun.screenK.zero_in hg hr, zero_smul, add_zero]

theorem sun_out (v : K) (x : KV 4) (hr : 0.38 ≤ |srad x - 3|) :
    sun v x = venue x := by
  unfold sun
  rw [Sun.screenK.zero_out hr, zero_smul, add_zero]

theorem sun_eq (hg : 0 < scenario.gap) (v : K) (x : KV 4)
    (hr : 3 + scenario.height (sdir x) + 20 * scenario.gap ≤ srad x)
    (ho : |srad x - 3| ≤ 0.36) :
    sun v x = scenario.shed (AxK.shiftT (advance v) x) := by
  unfold sun
  rw [Sun.screenK.one hg hr ho, one_smul, add_sub_cancel]

end Stage.Scenario

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
