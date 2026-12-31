module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneChartRoom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneLastLeg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneActualAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcBearings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneFrontLimit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Free flights, printing with high accuracy

Ray comparisons on the last leg, applying `Lane` and
`Corridor`. See `Captain`: `clear` for regularity, `det` for
noncausticity, `accuracy` for the precise hit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate

open scoped Dominance EvRW Tactic.Generic VDom

open Lens Kit Tune Ray Gauge

/-! ## The free flights
We apply the local comparison to the actual metric versus the
station on a last leg. LastLeg provides the two key ingredients,
the clear window and bounded duration. For these flights we use
ordinary launch frequencies, even though other legs can change
frequency dramatically. -/

section
variable [Epoch]

structure Captain : Prop extends Guide where
  station : ClearAir stationI
  actual : ActualSills tuned
  pre : PreliminarySills

end

theorem captain : Usually Captain := by
  generic[8] e =>
    have g : Guide := demand% guide
    have : Ladder := demand% ladder
    exact ⟨g, g.air, (demand% actualSills) tuned (.all tuned_norm), demand% preliminarySills⟩

variable [Epoch]

/-- Nominal and actual centers. Both unnormalized. -/
@[expose] def target [Cur] (p : Port) : Pose := (seat p.gate).center (optic.label p)
@[expose] def sent [Cur] (p : Port) (i : ℤ) : Pose := (sillAt p.gate i).center (optic.label p)

variable {p : ℋ Port} {i : ℋ ℤ} {t : ℋ ℝ}
local notation "stem" => (Cast.stem p i)
local notation "dust" => H.val ^ (-0.47 : ℝ)

theorem start_time [Cur] (p : Port) (i : ℤ) : (Cast.stem p i).u = gateTime + mark i := by rfl

namespace Captain

variable (c : Captain)
include c

section
variable (hp : Ev (board.HasPort p))
include hp

theorem time : Ev ((sillAt p.gate i).time = (stem).u) := by
  evt [c.actual.time (port_gate hp)] with h
  rw [sillAt, Sill.time_shift, sill, h, start_time]

theorem seat_eq : Ev ((sillPre p.gate).center (optic.label p) = target p) := by
  evt [c.pre.seat_eq (port_gate hp)] with h
  rw [Sill.center, Sill.cov, h.1, h.2]
  rfl

theorem aim : K.g.Dom (sent p i - target p) dust := by
  have ha := (c.actual.ready_base hp).close_center (c.pre.ready_base hp)
    (c.actual.close (port_gate hp))
  have he : Ev (sent p i = (sillOn tuned p.gate).center (optic.label p)) :=
    .all (Sill.center_shift ..)
  evrw [he, ← c.seat_eq hp]
  dominance only [ha]

theorem place : Ev (len (target p).1 ≤ 0.4) := by
  have h := c.flat_room.wide
  have hs := c.seated.center_cv (port_gate hp)
  rw [site_eq] at hs
  evt [hs.ev (Metric.closedBall_mem_nhds _ h.radius)] with hx
  exact (h.region _ (subset_closure (h.site _ hx))).1.le

theorem sound : SoundPose (target p) := by
  have hr := c.pre.ready_base hp
  have h : Ev (‖(target p).1‖ ≤ 0.4) :=
    (c.place hp).mono fun h => (norm_le_len _).trans h
  refine ⟨Dom.prodMk (y := (target p).1) (z := (target p).2) (by dominance only [h]) ?_, ?_⟩
  · evrw [← c.seat_eq hp]; exact hr.center_cov
  · evrw [← c.seat_eq hp]; exact hr.center_lower

theorem point : Ev (Shot.pt stationI (stem).u (t, target p) = (stem).pt t) := by
  evt [c.station.flows (stem).u t (c.sound hp)] with h
  unfold Cast.pt Cast.pose
  rw [show (stem).z = dir (target p) by rfl, dir, h.flow_dil (inv_pos.mpr h.freq_start)]
  rfl

theorem heading : Ev (dir (flow stationI 0 (stem).u t (target p)) = dir ((stem).pose t)) := by
  evt [c.station.flows (stem).u t (c.sound hp)] with h
  exact h.dflow_dir.symm

end

theorem reference (h : Last p i t) : SegmentData stationI (stem).u t (target p) :=
  ⟨c.station.safe (q := ((stem).u, t, target p))
      ⟨by dominance! only [c.toGuide.short h], c.sound h.port⟩,
    c.sound h.port, fun _ _ => c.station.mild _⟩

theorem noncaustic (h : Last p i t) :
    K.Lo 0 (frontD stationI (stem).u (target p) t
      (frontSeed stationI (stem).u (target p))).det := by
  have := c.backdrop
  have b := nominal_det c.flat_room (c.place h.port) (c.sound h.port).ne (c.toGuide.short h)
  dominance only [b]

end Captain

/-- Admissible error exponents on a last leg. On a printing ray we
work more tightly; elsewhere arbitrary power-small errors are fine. -/
structure RateOK (p : ℋ Port) (i : ℋ ℤ) (t : ℋ ℝ) (b : ℝ) : Prop extends Last p i t where
  neg : b < 0
  floor : -0.14 ≤ b
  tight : Dry p i t ∨ b = -0.14

variable {b : ℝ}
local notation "scale" => H.val ^ b
local notation "width" => H.val ^ (0.9 * b)

theorem RateOK.sub (h : RateOK p i t b) {u : ℋ ℝ} (hu : Ev (u ∈ Set.uIcc (stem).u t)) :
    RateOK p i u b :=
  ⟨h.toLast.sub hu, h.neg, h.floor, h.tight.imp_left fun d => d.sub hu⟩

theorem Last.tight (h : Last p i t) : RateOK p i t (-0.14) :=
  ⟨h, by norm_num, le_rfl, Or.inr rfl⟩

namespace Captain
open scoped Price

variable [Ladder] (c : Captain)
include c

theorem corridor_clear (h : RateOK p i t b) {x : ℋ (X 4)}
    (hx : K.g.Dom (x - (stem).pt t) width) :
    Clearance.Regular x := by
  have hclose : Close x ((stem).pt t) := by vdom [hx, h.neg]
  rcases h.tight with dry | rfl
  · exact (c.toGuide.dry_clear h.toLast dry hclose).toRegular
  · exact c.toGuide.tube_clear h.toLast (by vdom [hx])

theorem corridor (h : RateOK p i t b) :
    Corridor stationI (stem).u t (target p) g0I width scale := by
  refine ⟨c.reference h.toLast, ?_, by dominance only [h.neg],
    by dominance only [h.neg], by dominance only⟩
  intro u hu x hx
  evrw [c.point (i := i) (t := u) h.port] at hx
  have reg := c.corridor_clear (h.sub hu) hx
  exact ⟨c.station.mild x, reg.mild c.toDesk,
    (reg.station.lower (room_for 1)).mono (by dominance only [h.floor])⟩

omit [Ladder] in
theorem offset (h : RateOK p i t b) : K.g.Dom (sent p i - target p) scale := by
  dominance only [h.floor, c.aim (i := i) h.port]

variable {w : ℋ Pose} (h : RateOK p i t b) (hw : K.g.Dom (w - target p) (H.val ^ b))
include h hw

theorem position : K.g.Dom (Shot.pt g0I (stem).u (t, w) - (stem).pt t) scale := by
  evrw [← c.point (i := i) (t := t) h.port]
  exact event_gap ((c.corridor h).lane.finish hw).close t

theorem regular : Clearance.Regular (Shot.pt g0I (stem).u (t, w)) :=
  c.corridor_clear h ((c.position h hw).trans (by dominance only [h.neg]))

theorem window (dry : Dry p i t) : Window (Shot.pt g0I (stem).u (t, w)) :=
  c.toGuide.dry_clear h.toLast dry (by vdom [c.position h hw, h.neg])

theorem safe : Lens.Safe g0I (stem).u t w :=
  ((c.corridor h).lane.data hw).safe

theorem clear : ClearFlight g0I (stem).u t w (K.val ^ z) :=
  (c.safe h hw).clear (by dominance only) fun _ hu =>
    flight_cap (by price only) ((c.regular (h.sub hu) hw).band c.toDesk)

theorem macro_clear (dry : Dry p i t) : ClearFlight g0I (stem).u t w (H.val ^ (0.01 : ℝ)) :=
  (c.safe h hw).clear (by dominance only) fun _ hu =>
    (c.window (h.sub hu) hw (dry.sub hu)).fly c.toDesk

theorem low_pose : K.g.Drift 3 (Shot.pose g0I (stem).u) (t, w) 1 1 := by
  have pose := ((c.safe h hw).low (k := 3) (by decide)
    fun _ hu => (sym_tensor (c.regular (h.sub hu) hw).low).lower (room_for (3+1))).pose
  exact .of_ordinary ((pose.mono (by dominance only)).comp (f := fun x => ((stem).u, x))
    ((Drift.const _).prodMk (unit_drift ..)).fits_one)

theorem det : K.Lo 0 (frontD g0I (stem).u w t (frontSeed g0I (stem).u (sent p i))).det := by
  have hm := (c.corridor h).front (c.offset h) hw
  dominance only [hm.left.det_sub hm.right hm.diff, h.neg, c.noncaustic h.toLast]

theorem track :
    ¬ K.Lo 0 (dir (Shot.pose g0I (stem).u (t, w)) - dir ((stem).pose t)) := by
  have hp := (c.corridor h).lane.finish hw
  evrw [← c.heading (i := i) (t := t) h.port]
  have d : K.g.Dom
      (dir (Shot.pose g0I (stem).u (t, w)) - dir (flow stationI 0 (stem).u t (target p))) scale :=
    hp.close.fst.prodMk (hp.close.snd.bearing_left (.of_ordinary hp.here.pitch.lo))
  vdom! [d, (c.corridor h).small]

end Captain

theorem Captain.allowance [Ladder] (c : Captain) (h : Last p i t) {w : ℋ Pose}
    (near : ¬ K.Lo 0 (w - sent p i))
    (extra : ¬ Dry p i t → H.Bd (-0.4) (w - sent p i)) :
    ∃ b, RateOK p i t b ∧ K.g.Dom (w - target p) (H.val ^ b) := by
  by_cases dry : Dry p i t
  · have d : ¬ H.Lo 0 (w - target p) := by vdom [near, c.aim (i := i) h.port]
    obtain ⟨a, ha, bd⟩ := Scale.not_lo_iff.mp d
    obtain ⟨b, hab, hb, hb'⟩ : ∃ b : ℝ, a ≤ b ∧ -0.14 ≤ b ∧ b < 0 :=
      ⟨_, le_max_left _ _, le_max_right _ _, max_lt ha (by norm_num)⟩
    exact ⟨b, ⟨h, hb', hb, Or.inl dry⟩, by dominance only [hab, bd]⟩
  exact ⟨_, h.tight, by vdom [extra dry, c.aim (i := i) h.port]⟩

open ER Set

/-! ## A true print shot

The launch reference was aimed for the nice host. That trajectory
ends *exactly* at the print point. In aligned coordinates it
has derivative close to that of the aligned nominal trajectory,
hence runs in the thin cone where clearance gives a sharp
metric comparison. This one-sided comparison (along the nice-host
ray) suffices, using only mild bounds on the tube. -/

private abbrev hostI : ℋ StableAttractors.Lens.Field := tensor (gHostNiceOn tuned)

namespace Captain

variable (c : Captain)
include c

private theorem nice_periodic (i : ℋ ℤ) :
    Ev (Function.Periodic hostI (step i)) := by
  evt [c.host.nice.host.periodic] with h
  exact fun x => congrArg unpack (h.int_mul i x)

variable {late : ℋ Bool}
local notation "T" => (printT late i)
local notation "atHost(" t ")" => (Shot.pt hostI (Cast.u stem) (t, sent p i))

private theorem nice_hit (hp : Ev (board.Prints p late)) : Ev (atHost(T) = fromPrint late i 0) := by
  evt [c.actual.print hp, c.toDesk.print_tick late i, c.nice_periodic i] with hit tick per
  change Function.Periodic hostI (X.cons (mark i) 0) at per
  rw [tick, zero_add]
  unfold Shot.pt Shot.pose
  dsimp only
  rw [start_time, printT, flow_periodic per, sent, sillAt, Sill.center_shift]
  change event _ _ = chartOn tuned (X.cons (printTime late) Cyl.focus) + X.cons (mark i) 0
  rw [← hit, event, event, ← X.cons_add, add_zero]
  rfl

variable [Ladder]
local notation "roof" => H.val ^ (-0.12 : ℝ)

private theorem nice (h : Last p i t) : Lane stationI (stem).u t (target p) hostI roof dust :=
  ⟨c.reference h, fun _ _ _ _ => (host_air c.host.nice.host).mild _,
    fun _ _ => ((stock_gap c.host.nice.host _).lower (room_for 1)).of_ordinary.mono
      (by unfold sep; dominance only),
    by dominance only, by dominance only⟩

private theorem path_gap (h : Last p i t) :
    K.g.Dom (atHost(t) - Shot.pt stationI (stem).u (t, target p)) dust :=
  event_gap ((c.nice h).finish (c.aim (i := i) h.port)).close t

private theorem host_track (h : Last p i t) : K.g.Dom (atHost(t) - (stem).pt t) dust := by
  evrw [← c.point (i := i) (t := t) h.port]
  exact c.path_gap h

private def delta [Cur] (p : Port) (i : ℤ) (t : ℝ) : X 4 :=
  let s := (Cast.stem p i).u
  chartInv (Shot.pt hostI s (t, sent p i)) - Ep.station.orbit.psi (Shot.pt stationI s (t, target p))

private theorem delta_deriv (h : Last p i t) :
    ∃ v : ℋ (X 4), Ev (HasDerivAt (delta p i) v t) ∧ K.g.Dom v dust := by
  have lane := c.nice h
  have dw := c.aim (i := i) h.port
  have slope := (lane.finish dw).slope
  have M := c.toDesk.reverse
  have mat := M.mates (c.path_gap h) (by unfold sep; dominance only)
  refine ⟨_, ?_, (mat.apply ((Mates.std 1).cons slope.fst)).diff⟩
  evt [M.diff (atHost(t)), M.diff0 (Shot.pt stationI (stem).u (t, target p)),
    (lane.data dw).safe.flows, lane.reference.safe.flows] with a b actual base
  exact (a.hasFDerivAt.comp_hasDerivAt t actual.event_deriv).sub
    (b.hasFDerivAt.comp_hasDerivAt t base.event_deriv)

variable (hp : Ev (board.Prints p late))
include hp

omit [Ladder] in
private theorem zero : Ev (delta p i T = 0) := by
  have valid := (c.toGuide.hit_last (i := i) hp).1.port
  evt [c.nice_hit (i := i) hp, c.point (i := i) (t := T) valid,
    c.toGuide.hit_axis (i := i) hp, c.toDesk.left (vertexAt late i), c.toGuide.left_stat]
    with hit pt axis left st
  unfold delta
  dsimp only
  rw [hit, pt, axis, fromPrint, zero_add, left]
  exact sub_eq_zero.mpr (st (vertexAt late i)).symm

private theorem secant_gap (ht : Ev (t ∈ uIcc (stem).u T)) :
    K.g.Dom (rel (chartInv (atHost(t))) - xy stem t) (dust * ‖t-T‖) := by
  have h := (c.toGuide.hit_last (i := i) hp).1
  have hd : K.g.Dom (delta p i t - delta p i T) (dust * ‖t-T‖) := by
    apply dom_interval
    intro u hu
    refine c.delta_deriv (h.sub ?_)
    evt [ht, hu]
    exact uIcc_subset_uIcc right_mem_uIcc ht hu
  refine (hd.clm (X.tailL 3)).congr ?_
  evt [c.zero (i := i) hp, c.point (i := i) (t := t) h.port] with he pt
  rw [he, sub_zero, delta]
  dsimp only [xy, rel]
  rw [map_sub, pt, sub_sub_sub_cancel_right]
  rfl

local notation "sharp" => K.val ^ (-80 * theta)

omit hp [Ladder] in
private theorem nice_raw (x : ℋ (X 4)) : Gap gHost (gHostNiceOn tuned) x sharp := by
  have h := c.host.smooth.host x
  apply Gap.symm
  refine Gauge.Sym.of_one_cost (h.uc.lower cut_le_host) fun w hw _ => ?_
  dominance! only [h.bound w (le_trans hw cut_le_host)]

private theorem sharp_gap (ht : Ev (t ∈ uIcc (stem).u T)) :
    K.g.Sym cut (g0I - hostI) (atHost(t)) 1 sharp := by
  obtain ⟨h, le⟩ := c.toGuide.hit_last (i := i) hp
  have hi : Ev (t ∈ Icc (stem).u T) := by
    evt [ht, le]
    exact uIcc_of_le le ▸ ht
  have close : Close (atHost(t)) ((stem).pt t) := by vdom [c.host_track (h.sub ht)]
  refine ((c.toGuide.sharp_print hp hi close ?_).trans (c.nice_raw _)).tensor
  have ht' : Ev (t ≤ T) := hi.mono fun a => a.2
  vdom! [c.secant_gap hp ht, ht', c.toGuide.Bbig]

private theorem true_lane :
    Lane hostI (stem).u T (sent p i) g0I roof (K.val ^ (-0.9 : ℝ)) := by
  have h := (c.toGuide.hit_last (i := i) hp).1
  refine ⟨(c.nice h).data (c.aim (i := i) h.port), ?_, ?_, by dominance only, by dominance only⟩
  · intro u hu x hx
    apply Clearance.Regular.mild c.toDesk
    exact c.toGuide.tube_clear (h.sub hu) (by vdom! [hx, c.host_track (h.sub hu)])
  · intro u hu
    exact ((c.sharp_gap hp hu).lower (room_for 1)).mono (by dominance only)

theorem accuracy {w : ℋ Pose} (hw : K.Bd (-0.9) (w - sent p i)) :
    K.Bd (-0.9) (Shot.pt g0I (stem).u (T, w) - fromPrint late i 0) := by
  evrw [← c.nice_hit (i := i) hp]
  have d := event_gap ((c.true_lane (i := i) hp).finish (w := w) (by dominance only [hw])).close T
  dsimp only [Shot.pt, Shot.pose]
  dominance only [d]

end Captain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
