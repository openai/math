module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# The command windows and scales

Timing/layout data for Paper II §24. Slots move between length/time units, with
an overlap. All times here are slot times. A shell centered at 0 tries to carry
out a program from the first window `[tEnter,tUnpack]` until the last one
`[tPlace,tBack]`; we do this in the early part of the slot.

* **Minus**, `tEnter` to `tTurn`: align packets ("registration"), unpack,
  a gap available to the user, load, approach (a stretch), dwell.
* **Shear**, `tTurn` to `tReset`: move side-region aperture and main body with one
  command. In applications we may end the desired main sequence
  with a pause.
* **Plus**, `tReset` to `tBack`: reset aperture, depart, pack, place.

Placement anticipates the motion bringing the packets back to center 0
of next slot at `tEnter`, where registration takes over.

Spatial units: the main program uses slot lengths. For the aperture
we work in side-region units, centered at `pSide` on axis (the last of
the three axes; order here is X, Z, Y), length unit `rSide`. And similarly for the incoming
packets at registration, except centered at 0 ("arrival units").

Here we also put program basics: `Program.Wave` for regular velocity commands;
the excursion fraction; and `Active` pulses.
Also: `tick` for parametrizing windows; side coordinate conversion;
program degree availability.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Metric
open scoped FastCol

variable [Scale]

namespace Program


/-- Time-dependent velocity jet. -/
abbrev Wave (d : ℕ) := 𝓡 → Col (Analysis.Harmonic.SolidHarmonic.VJet d)

abbrev cost := Real.exp (0.0001 * Ex.g)

/-- Common time-step radius for jet control. -/
abbrev step := Real.exp (-(10 * Ex.g))

/-- Command amplitude (parameter `a`) and jet control at radius `step`. -/
structure Clear {d : ℕ} (u : Wave d) (a : ℝ) : Prop where
  reg : Regular u
  jet (t) : JetBound {v | ‖v‖ ≤ step} u t a

/-- Variation budget. -/
abbrev tolerance := Real.exp (-1e36)

/-- Readable command piece; typically the jet is the velocity polynomial
in normalized spatial coordinates on the full program radius `Rc`. -/
abbrev Playable {d : ℕ} (u : Wave d) := Clear u cost

/-- Two such pieces close enough to pass from a nominal to an actual program. -/
def Near {d : ℕ} (u v : Wave d) : Prop := ∀ t, ‖u t - v t‖ ≤ tolerance

/-- Fractional reduction of the string tension at the dip of an excursion. -/
class Percent where
  frac : 𝓡
  bound : ‖frac‖ ≤ 1

end Program

namespace TwoRegionControl

open Program

/-! ## Schedule -/

section

variable [p : Params]

abbrev e (i : ℚ) : ℝ := Real.exp (p.S i)
abbrev power (i : ℚ) : 𝓡 := cpowN (p.S i)

/-- Side-region length unit. -/
abbrev rSide : 𝓡 := ns (Ex.ap - Ex.side)

/-- Side point. -/
abbrev pSide : AsymptoticVector3 := Pi.single 2 rSide

/-- Side units to slot coordinates. -/
def ofSide (x : AsymptoticVector3) := pSide + rSide • x

/-- Slot coordinates to side units. -/
def toSide (x : AsymptoticVector3) := rSide⁻¹ • (x - pSide)

/-- Aperture width `width 1` and its powers. -/
abbrev width (u : ℝ) : 𝓡 := ns (-(1e-6 * Ex.side * u))
abbrev wi (u : ℝ) : ℝ := scalePowerNorm (-(1e-6 * Ex.side * u))

/-- Basic shear rate (Ω of §24). -/
abbrev ω : 𝓡 := power 195

/-- Short time unit for fast maneuvers. -/
abbrev apTime : 𝓡 := (power 185)⁻¹

def tEnter : 𝓡 := 0.009
def tUnpack : 𝓡 := 0.012
def tGap : 𝓡 := 0.015
def tLoad : 𝓡 := 0.07
def tApproach : 𝓡 := 0.08 - apTime
def tDwell : 𝓡 := 0.08
def tTurn : 𝓡 := 0.1
def tReset : 𝓡 := 0.30
def tDepart : 𝓡 := tReset + apTime
def tPack : 𝓡 := tDepart + apTime
def tPlace : 𝓡 := tPack + apTime
def tBack : 𝓡 := tPlace + apTime

end

/-! ## Interval lengths and comparisons -/

section

theorem enter_pos : 0 < tEnter := by norm_num only [tEnter]

theorem enter_lt_unpack : tEnter < tUnpack := by norm_num only [tEnter, tUnpack]

theorem unpack_lt_gap : tUnpack < tGap := by norm_num only [tUnpack, tGap]

theorem gap_lt_load : tGap < tLoad := by norm_num only [tGap, tLoad]

theorem dwell_lt_turn : tDwell < tTurn := by norm_num only [tDwell, tTurn]

theorem turn_lt_reset : tTurn < tReset := by norm_num only [tTurn, tReset]

theorem norm_unpack_sub_enter : ‖tUnpack - tEnter‖ = 1 := by
  norm_num only [tUnpack, tEnter, norm_div, norm_ofNat_col]

theorem norm_gap_sub_unpack : ‖tGap - tUnpack‖ = 1 := by
  norm_num only [tGap, tUnpack, norm_div, norm_ofNat_col]

theorem norm_turn_sub_dwell : ‖tTurn - tDwell‖ = 1 := by
  norm_num only [tTurn, tDwell, norm_div, norm_ofNat_col, norm_one]

theorem norm_dwell_sub_load : ‖tDwell - tLoad‖ = 1 := by
  norm_num only [tDwell, tLoad, norm_div, norm_ofNat_col, norm_one]

namespace watch

theorem enter_gap : tEnter < tGap := enter_lt_unpack.trans unpack_lt_gap

theorem enter_load : tEnter < tLoad := enter_gap.trans gap_lt_load

theorem load_pos : 0 < tLoad := enter_pos.trans enter_load

theorem load_turn : tLoad < tTurn := by norm_num only [tLoad, tTurn]

theorem enter_turn : tEnter < tTurn := enter_load.trans load_turn

theorem enter_one : tEnter < 1 := by norm_num only [tEnter]

end watch

variable [p : Params]

theorem apTime_pos : 0 < apTime := inv_pos.mpr (cpowN_pos _)

theorem norm_apTime : ‖apTime‖ = (e 185)⁻¹ := by
  rw [apTime, power, norm_inv, norm_cpowN]

theorem norm_apTime_lt : ‖apTime‖ < 1 :=
  norm_apTime.trans_lt (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (p.S_pos _)))

theorem load_lt_approach : tLoad < tApproach := by
  change tLoad < tDwell - apTime
  exact lt_sub_comm.mpr (col_lt (by norm_num only [tLoad, tDwell])
    (norm_apTime_lt.trans_eq norm_dwell_sub_load.symm))

theorem norm_approach_sub_load : ‖tApproach - tLoad‖ = 1 := by
  change ‖tDwell - apTime - tLoad‖ = 1
  rw [sub_right_comm, sub_eq_add_neg _ apTime]
  have h := (norm_neg apTime).trans_lt (norm_apTime_lt.trans_eq norm_dwell_sub_load.symm)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le,
    norm_dwell_sub_load]

theorem approach_lt_dwell : tApproach < tDwell := sub_lt_self _ apTime_pos

theorem dwell_sub_approach : tDwell - tApproach = apTime := sub_sub_cancel _ _

theorem reset_lt_depart : tReset < tDepart := lt_add_of_pos_right _ apTime_pos

theorem depart_sub_reset : tDepart - tReset = apTime := add_sub_cancel_left ..

theorem depart_lt_pack : tDepart < tPack := lt_add_of_pos_right _ apTime_pos

theorem pack_sub_depart : tPack - tDepart = apTime := add_sub_cancel_left ..

theorem pack_lt_place : tPack < tPlace := lt_add_of_pos_right _ apTime_pos

theorem place_sub_pack : tPlace - tPack = apTime := add_sub_cancel_left ..

theorem place_lt_back : tPlace < tBack := lt_add_of_pos_right _ apTime_pos

theorem back_sub_place : tBack - tPlace = apTime := add_sub_cancel_left ..

theorem back_sub_reset : tBack - tReset = 4 * apTime := by
  unfold tBack tPlace tPack tDepart
  ring

namespace watch

theorem approach_turn : tApproach < tTurn := approach_lt_dwell.trans dwell_lt_turn

theorem reset_pack : tReset < tPack := reset_lt_depart.trans depart_lt_pack

theorem pack_back : tPack < tBack := pack_lt_place.trans place_lt_back

theorem turn_pack : tTurn < tPack := turn_lt_reset.trans reset_pack

theorem reset_place : tReset < tPlace := reset_pack.trans pack_lt_place

theorem turn_place : tTurn < tPlace := turn_lt_reset.trans reset_place

theorem reset_back : tReset < tBack := reset_pack.trans pack_back

theorem approach_pack : tApproach < tPack := approach_turn.trans turn_pack

theorem back_lt : tBack < 0.31 := by
  rw [← sub_lt_sub_iff_right tReset, back_sub_reset]
  have d : 0.31 - tReset = 1 / 100 := by norm_num only [tReset]
  rw [d]
  refine col_lt (by norm_num only) ?_
  rw [norm_div, norm_mul, norm_one, norm_ofNat_col, norm_ofNat_col, div_one, one_mul]
  exact norm_apTime_lt

theorem back_one : tBack < 1 := back_lt.trans (by norm_num only)

end watch

theorem turn_lt_back : tTurn < tBack := turn_lt_reset.trans watch.reset_back

theorem watch.back_pos : 0 < tBack := (enter_pos.trans watch.enter_turn).trans turn_lt_back

end

/-! ## Window reparametrization -/

/-- Clock: from unit time to time in one window. -/
def tick (a b t : 𝓡) := a + (b - a) * t

/-- Inverse of tick (slot time to window time). -/
def untick (a z t : 𝓡) := (t - a) / (z - a)

variable {a b z : 𝓡}

theorem tick_zero (a b) : tick a b 0 = a := by simp [tick]
theorem tick_one (a b) : tick a b 1 = b := by simp [tick]

theorem monotone_tick (hab : a ≤ b) : Monotone (tick a b) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)) _

theorem tick_mem (hab : a ≤ b) {t} (ht : t ∈ Icc (0 : 𝓡) 1) :
    tick a b t ∈ Icc a b :=
  ⟨(tick_zero _ _).symm.trans_le (monotone_tick hab ht.1),
    (monotone_tick hab ht.2).trans_eq (tick_one _ _)⟩

theorem untick_left (a z) : untick a z a = (0 : 𝓡) := by simp [untick]
theorem untick_right (ha : a < z) : untick a z z = 1 := div_self (sub_pos.mpr ha).ne'

theorem tick_untick (h : a < z) (t) : tick a z (untick a z t) = t := by
  rw [tick, untick, mul_div_cancel₀ _ (sub_pos.mpr h).ne', add_sub_cancel]

theorem untick_tick (h : a < z) (t) : untick a z (tick a z t) = t := by
  rw [untick, tick, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']

theorem strictMono_tick (h : a < z) : StrictMono (tick a z) :=
  fun _ _ hx => add_lt_add_right (mul_lt_mul_of_pos_left hx (sub_pos.mpr h)) _

theorem untick_mem (h : a < z) {t} (ht : t ∈ Icc a z) : untick a z t ∈ Icc (0 : 𝓡) 1 := by
  constructor <;> apply (strictMono_tick h).le_iff_le.mp
  · rw [tick_zero, tick_untick h]; exact ht.1
  · rw [tick_one, tick_untick h]; exact ht.2

/-! ## Active pulses -/

/-- Size, rate and support of a pulse. -/
structure Active {d : ℕ} (a b : 𝓡) (u : Wave d) (L : ℝ) : Prop where
  reg : Regular u
  jet (t) : JetBound (closedBall 0 L⁻¹) u t L
  supp {t} : u t ≠ 0 → t ∈ Ioo a b

namespace Active

variable {d : ℕ} {a' b' : 𝓡} {u : Wave d} {L : ℝ}

theorem eq_zero (hu : Active a b u L) {t} (h : t ∉ Ioo a b) : u t = 0 :=
  not_ne_iff.mp fun hn => h (hu.supp hn)

theorem before (hu : Active a b u L) {t} (h : t ≤ a) : u t = 0 :=
  hu.eq_zero fun ht => h.not_gt ht.1

theorem after (hu : Active a b u L) {t} (h : b ≤ t) : u t = 0 :=
  hu.eq_zero fun ht => h.not_gt ht.2

theorem widen (hu : Active a b u L) (hl : a' ≤ a) (hr : b ≤ b') :
    Active a' b' u L :=
  ⟨hu.reg, hu.jet, fun h => Ioo_subset_Ioo hl hr (hu.supp h)⟩

end Active

/-! ## Side coordinates -/

namespace Assembly

variable [Params]

theorem ofSide_abs (x) : ofSide x = rSide • (asymptoticUnitVec 2 + x) := by
  rw [smul_add]
  simp [ofSide, pSide, asymptoticUnitVec]
  funext i
  by_cases h : i = 2 <;> simp [h]

theorem norm_pSide : ‖pSide‖ = ‖rSide‖ := Pi.norm_single ..

theorem rSide_ne : rSide ≠ 0 := (cpowN_pos _).ne'

theorem norm_rSide [FarApart] : 1 < ‖rSide‖ := by
  rw [rSide, ns, norm_cpowN, Real.one_lt_exp_iff]
  separate

theorem norm_of {x} (hx : ‖x‖ ≤ 1) : ‖ofSide x‖ ≤ ‖rSide‖ := by
  unfold ofSide
  exact (IsUltrametricDist.norm_add_le_max ..).trans <| max_le norm_pSide.le <| by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx

theorem dist_of (x y) : ‖ofSide x - ofSide y‖ = ‖rSide‖ * ‖x - y‖ := by
  rw [ofSide, ofSide, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]

theorem pSide_add_norm {x : AsymptoticVector3} (hx : ‖x‖ < ‖rSide‖) : ‖pSide + x‖ = ‖rSide‖ := by
  rw [← norm_pSide] at hx ⊢
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne', max_eq_left hx.le]

theorem norm_of_disk {x} (hx : ‖x‖ < 1) : ‖ofSide x‖ = ‖rSide‖ :=
  pSide_add_norm (by rw [norm_smul]; exact mul_lt_of_lt_one_right (norm_pos_iff.mpr rSide_ne) hx)

theorem side_norm [FarApart] {x : AsymptoticVector3} (hx : ‖x‖ < 1) : ‖pSide + x‖ = ‖rSide‖ :=
  pSide_add_norm (hx.trans norm_rSide)

theorem of_to (x) : ofSide (toSide x) = x := by
  rw [ofSide, toSide, smul_inv_smul₀ rSide_ne, add_sub_cancel]

theorem to_of (x) : toSide (ofSide x) = x := by
  rw [toSide, ofSide, add_sub_cancel_left, inv_smul_smul₀ rSide_ne]

theorem dist_to (x y) : ‖toSide x - toSide y‖ = ‖rSide‖⁻¹ * ‖x - y‖ := by
  rw [toSide, toSide, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv]

end Assembly

/-! ## Degree available in applications

The workspace construction will require a sufficiently large degree;
the port choice is big enough.
-/

omit [Scale]

variable [p : Params] [Capacity] [Capacity.PortLaw]

theorem fits_degree [FarApart] : p.K 1040 ≤ Capacity.degree := by
  rw [Capacity.PortLaw.degree_eq]
  exact Nat.cast_le (α := ℝ) |>.mp (by unfold Ex.port; push_cast; separate)

include p in
theorem two_le_degree : 2 ≤ Capacity.degree := by
  rw [Capacity.PortLaw.degree_eq]
  exact Nat.le_mul_of_pos_right _ (p.K_pos _)

end TwoRegionControl
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
