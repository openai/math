module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstHeatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstRoster
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstIndex -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSafety -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule.ThirdPacketBurstScheduleAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedgeDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Lane geometry

Support versus clearance zones for profiles sent in the birth roster.

When the parcel cage passes through an aligned point:

* Transverse radius ρ comparable to depth in powers (bounded and
  bounded away from zero in the comoving variables).
* Good slope margin by safety reserve: `Drawer` before tuning,
  with the longitudinal bound propagated by exact scaling.
* At power-small depth, between the barriers, in the wedge.

We need this for localization of pulses and also profile-shaped
residuals (CP); and a time limitation: even if a pulse isn't
explicitly cut off, being in its support region `Aisle` (also
restricting distance from axis) implies a latest time via an upper
bound on depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic

open Wedge Packet

@[expose] public section
variable [Epoch]

/-- Consequences of cage support at aligned point y. -/
structure InLane (i : ℋ BID) (y : ℋ (X 4)) : Prop where
  space : K.Bd 0 (X.tail ((birth i).uncom y))
  radius : K.g.Dom ((drum 100).ρ y) ((birth i).d (y 0))
  radial : K.g.Dom ((birth i).d (y 0)) ((drum 100).ρ y)
  size : K.g.Dom (Splice.size y) ((birth i).d (y 0))
  gap : Ev (|(drum 100).v y| < 0.00001 * rimWidth * (drum 100).ρ y)
  active : ¬ K.Lo 0 ((birth i).d (y 0)) →
    Ev (y ∈ Spool.plain.slow.active ∩ Spool.plain.slow.punct)
  wedge : ¬ K.Lo 0 ((birth i).d (y 0)) →
    Ev (∀ a ∈ Set.Icc (0.1 : ℝ) 100, chart y ∈ Ep.wedge a)

/-- Lane results. `Aisle` is cage support plus a distance restriction. -/
structure Lanes : Prop where
  lane {i : ℋ BID} {y : ℋ (X 4)} :
    Born i → Ev (X.tail ((birth i).uncom y) ∈ (birth i).parcel.cage) →
    InLane i y
  aisle {i : ℋ BID} {y : ℋ (X 4)} :
    Born i → Ev (Aisle (birth i).parcel (birth i).center y) →
    K.Bd 0 ((birth i).d (y 0))
  endTime : Ev (∀ i : BID, i.2 ∈ origins → ∀ y,
    Aisle (birth i).parcel (birth i).center y → y 0 ≤ (birth i).atDepth (-0.001))
  cold {i : ℋ BID} {y : ℋ (X 4)} :
    Born i → Ev (X.tail ((birth i).uncom y) ∈ (birth i).parcel.cage) →
    ¬ K.Lo 0 ((birth i).d (y 0)) →
    Ev (Aisle (birth i).parcel (birth i).center y)

end

-- begin internal

section
open scoped Dominance Price
variable [Epoch]

private structure LaneData : Prop where
  ready : BirthSchedule.Ready
  weights : Weights rates
  rims : Rims
  near : Ev (Nearby fun t => (uframe t).1)

variable (h : LaneData)
include h

private theorem cage_fits (i : ℋ BID) (hi : Born i) :
    Ev (∀ x ∈ (birth i).parcel.cage, Drawer.Fits safety x) := by
  have sh := (h.ready.proper i hi).shape
  have hw : Ev ((birth i).parcel.width ≤ drawer.width) := (h.ready.papers i hi).width
  evt [hw, sh.wide 1, h.ready.drawer_ok.fits] with hw hp fit
  intro x hx
  refine fit x ⟨hx.1.trans hw, (inv_anti₀ ?_ hw).trans hx.2.1⟩
  exact (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)).trans_le hp

-- Power-small radius and slope margin ⇒ active band and in the wedge.

private theorem deep {y : ℋ (X 4)} (small : ¬ K.Lo 0 ((drum 100).ρ y))
    (gap : Ev (|(drum 100).v y| < 0.00001 * rimWidth * (drum 100).ρ y)) :
    Ev (y ∈ Spool.plain.slow.active ∩ Spool.plain.slow.punct) ∧
    Ev (∀ a ∈ levels, chart y ∈ wedge a) := by
  have rt : Ev ((drum 100).ρ y ≤ rimTail) := by
    dominance only [small, h.rims.tailPos, h.rims.tailMag]
  obtain ⟨C, hC⟩ := h.rims.point
  rw [← Ev.and_iff]
  evt [gap, rt, h.rims.widthLarge 10000, hC, h.near] with gap rt width r near
  have sound (a : ℝ) (ha : a ∈ levels) : (play chart a).Sound :=
    (r.play near a ha).sturdy.toSound
  have top : 100 ∈ levels := ⟨by norm_num, le_rfl⟩
  have t : rimTail ≤ 1 := (sound _ top).tail_small.le.trans (by norm_num)
  have band (a : ℝ) (ha : a ∈ levels) : y ∈ (play chart a).band rimTail := by
    have g := abs_le.mp gap.le
    rw [← neg_mul] at g
    refine ⟨rt, le_trans (h.weights.barrier_le_mul _ ?_) g.1,
      g.2.trans (h.weights.mul_le_barrier (rt.trans t) ?_)⟩
    · change -0.05 * rimWidth ≤ _
      price only [width]
    · change _ ≤ 0.01 * a * rimWidth - 1
      price only [width, ha.1]
  constructor
  · refine ⟨⟨(sound _ top).band_subset_cove t (band _ top), (band _ top).2⟩, ?_⟩
    intro bad
    have he : (drum 100).rel y = 0 := sub_eq_zero.mpr bad
    have : (drum 100).ρ y = 0 := by simp [Drum.ρ, Drum.θ, he]
    price only [gap, this]
  · intro a ha
    rw [wedge_def]
    have t20 : rimTail ≤ 20 * rimTail :=
      le_mul_of_one_le_left (sound a ha).tail_pos.le (by norm_num)
    exact ⟨y, (sound a ha).band_subset_wedge t20 (band a ha), rfl⟩

private theorem safety_margin :
    Ev (safety < 0.00001 * rimWidth) := by
  evt [h.rims.widthSafe 2, h.rims.widthLarge 1e12] with h1 h2
  rw [sq_abs] at h1
  price only [h1, h2, sq_nonneg (safety - 100000)]

variable {i : ℋ BID} {y : ℋ (X 4)}

private theorem lane (hi : Born i)
    (hx : Ev (X.tail ((birth i).uncom y) ∈ (birth i).parcel.cage)) : InLane i y := by
  let d : ℋ ℝ := (birth i).d (y 0)
  let x : ℋ (X 3) := X.tail ((birth i).uncom y)
  have dp : Ev (0 < d) := Ev.all ((birth i).d_pos _)
  have fit : Ev (Drawer.Fits safety x) := by
    evt [cage_fits h i hi, hx] with fit hx
    exact fit _ hx
  have loc : Ev ((drum 100).rel y = dil rates d x) := by
    evt [dp]
    dsimp only [x]
    rw [Birth.uncom, uncom, X.tail_cons]
    exact (dil_dil_inv dp).symm
  -- Comoving transverse radius comparable to 1.
  obtain ⟨sb, se⟩ := safety_bound
  have s0 : Ev (0 < safety) := by evt [se]; exact zero_lt_one.trans_le se
  obtain ⟨bound, htail⟩ := Ev.and_iff.mp fit
  obtain ⟨lo, _⟩ := Ev.and_iff.mp htail
  have bd : K.Bd 0 x := by dominance only [bound, sb]
  have up : Ev (‖X.tail x‖ ≤ ‖x‖) := Ev.all (X.norm_tail_le x)
  have br : K.g.Dom (rho rates (X.tail x)) 1 :=
    h.weights.rho_dom_one.mpr (by dominance only [bd, up])
  have lr : K.g.Dom (1 : ℋ ℝ) (rho rates (X.tail x)) :=
    h.weights.one_dom_rho.mpr (by dominance only [lo, s0, sb])
  -- Transport the radius estimate and slope margin by homogeneity.
  have re : Ev ((drum 100).ρ y = d * rho rates (X.tail x)) := by
    evt [loc, dp]
    rw [Drum.ρ, Drum.θ, loc, tail_dil]
    exact h.weights.rho_adil dp.le
  have gap : Ev (|(drum 100).v y| < 0.00001 * rimWidth * (drum 100).ρ y) := by
    evt [fit, loc, re, s0, dp, safety_margin h] with fit loc re s0 dp sm
    have pos := h.weights.rho_pos.mpr (norm_pos_iff.mp ((inv_pos.mpr s0).trans_le fit.2.1))
    have first : dil rates d x 0 = d * x 0 := by simp [dil, wt]
    rw [Drum.v, loc, re, first, abs_mul, abs_of_pos dp, mul_left_comm _ d]
    exact mul_lt_mul_of_pos_left (fit.2.2.trans_lt (mul_lt_mul_of_pos_right sm pos)) dp
  have r : K.g.Dom ((drum 100).ρ y) d := by dominance only [br, re]
  have r' : K.g.Dom d ((drum 100).ρ y) := by dominance only [lr, re]
  have small : ¬ K.Lo 0 d → ¬ K.Lo 0 ((drum 100).ρ y) := by
    intro hd hpos
    exact hd (by dominance only [r, hpos])
  refine ⟨bd, r, r', ?_, gap, fun s => (deep h (small s) gap).1, fun s => (deep h (small s) gap).2⟩
  have v : K.g.Dom |(drum 100).v y| d := by
    dominance only [gap, r, h.rims.widthMag]
  exact r.max v

private theorem aisle (hi : Born i) (ha : Ev (Aisle (birth i).parcel (birth i).center y)) :
    K.Bd 0 ((birth i).d (y 0)) := by
  obtain ⟨hx, hy⟩ := Ev.and_iff.mp ha
  have st := lane h hi hy
  have : Ev (‖(drum 100).θ y‖ ≤ 1) := by
    evt [hx]
    exact (X.norm_tail_le _).trans hx
  have r : K.g.Dom ((drum 100).ρ y) 1 :=
    h.weights.rho_dom_one.mpr (show K.g.Dom ((drum 100).θ y) 1 by dominance only [this])
  dominance only [r, st.radial]

private theorem bounded (active : Ev (y ∈ Spool.plain.slow.active ∩ Spool.plain.slow.punct)) :
    Ev (‖(drum 100).rel y‖ ≤ 1) := by
  obtain ⟨C, hC⟩ := h.rims.point
  evt [active, hC] with hy r
  have sound : (drum 100).Sound :=
    (r.play r.station_near 100 ⟨by norm_num, le_rfl⟩).sturdy.toSound
  have le : rimTail ≤ 20 * rimTail := le_mul_of_one_le_left sound.tail_pos.le (by norm_num)
  have rel := sound.cove_rel (sound.cove_mono le hy.1.1)
  exact (rel.trans sound.patch_small).le.trans (by norm_num)

private theorem lanes_aux : Lanes := by
  refine ⟨lane h, aisle h, ?_, ?_⟩
  · rw [Ev.forall_iff]
    intro i
    rw [Ev.imp_iff, Ev.forall_iff]
    intro hi y
    rw [Ev.imp_iff]
    intro hy
    have : Ev ((birth i).d (y 0) ≤ K.val ^ (0.001 * p)) := by
      have hp : 0 < p := Epoch.tiny_pos _
      dominance only [aisle h hi hy, hp]
    evt [this]
    rw [Birth.d, depth, Real.rpow_def_of_pos K.pos, Real.exp_le_exp] at this
    have hk := h.ready.red
    unfold Birth.atDepth
    price only [this, hk]
  · intro i y hi hx small
    exact Ev.and_iff.mpr ⟨bounded h ((lane h hi hx).active small), hx⟩

end

-- end internal

public theorem lanes : Usually Lanes := /-impl-/ by
  generic e =>
    exact lanes_aux ⟨demand% BirthSchedule.ready, (demand% rates_good).weights, demand% rims,
      ((demand% uncutBook) tuned (Ev.all tuned_norm)).raw.maps.near⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
