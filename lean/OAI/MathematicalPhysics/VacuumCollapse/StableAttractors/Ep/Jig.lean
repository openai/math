module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdKitTangentAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkMin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Buffers
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitBackdrop
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPrinters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendOrderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusSpacing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.FrontAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI

/-!
# Choosing local gate placement families

Supply (proven generically) collects prerequisites from bus/circuit
layout, station geometry, printing requests and tangent selection's
scale setting. First prove the layout-independent frequency window,
then use layout. Place printing seats with exact calibration by
address slip; non-printers with freedom of center and aim (matching
probes where required). In all cases retain small slip freedom.
Verify uniform bounds, compactness of frames, and seed choice.

Shared part of the seating proof. Next:
spacing in SeatAPI, printing Jacobians in InkSeat.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Jig

set_option autoImplicit false
open Filter Topology

open scoped Price Tactic.Generic

open Set Kit Kit.Mount
open scoped Accelerate

class Supply [Epoch] : Prop extends StationBounds, Backdrop, Designed, Printers, InkOrders where
  room : flatStation.Roomy design
  roomEv : Ev (station.Roomy design)
  goodEv : Ev station.Good
  detector : Ev (∀ a, (a ∈ board.gates ∧ (board.node a).detect) ↔ a ∈ range detAddr)
  clear : ∃ ε > 0, Ev (∀ p, board.HasPort p → (board.node p.gate).detect →
    ε ≤ dist (optic.label p).dir ghost.dir)
  ink : ∃ C : ℝ, 0 < C ∧ Ev (InkGood C)
  apart (p q : ℋ (X 3)) (t : ℋ ℝ) :
    Ev (InkOK p) → Ev (InkOK q) → Ev (|t - gateTime| ≤ design.τ / 2) →
    K.Lo 0
      ((Ray.flow stationI 0 gateTime t (Ray.dir (inkLaunch false p))).1 -
       (Ray.flow stationI 0 gateTime t (Ray.dir (inkLaunch true q))).1)

lemma supply : Usually Supply := by
  generic[13] ep =>
    exact {
      toStationBounds := demand% station_bounds
      toBackdrop := demand% backdrop
      toDesigned := demand% designed
      toPrinters := demand% printers
      toInkOrders := demand% inkOrders
      room := demand% flatStation_roomy
      roomEv := demand% station_roomy
      goodEv := demand% station_good
      detector := demand% board_detect
      clear := demand% det_gap
      ink := demand% ink_good
      apart := demand% ink_apart
    }

open Kit.Buffers

lemma halves {E : Type} [PseudoMetricSpace E] {x y z : E} {ε : ℝ}
    (h : dist x y ≤ ε/2) (g : dist y z ≤ ε/2) : dist x z ≤ ε :=
  (dist_triangle x y z).trans ((add_le_add h g).trans_eq (add_halves _))

section
variable [Epoch] [Supply]

lemma time_pos : 0 < design.τ := Supply.room.wide.time
lemma radius_pos : 0 < design.gateRadius := Supply.room.wide.radius
lemma fan_unit : len design.fan = 1 := Supply.room.wide.fan

lemma temp : Temporal (flatI site) :=
  let ⟨_, h⟩ := Backdrop.metric.limit
  (h site).1.eventually_temporal.self_of_nhds

lemma temp_ev : Ev (∀ x, Temporal (stationI x)) :=
  Backdrop.metric.regular.mono fun ⟨_, h⟩ x => (h x).1.eventually_temporal.self_of_nhds

lemma near_site {ε : ℝ} (h : 0 < ε) :
    Ev (∀ x, dist x site ≤ cluster → dist (stationI x) (flatI site) ≤ ε) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    approach ((Backdrop.metric.cv (cv_close cluster_cv hx)).val) h

omit [Supply] in
lemma shrink {ε : ℝ} (h : 0 < ε) : Ev (cluster ≤ ε) :=
  cluster_cv.ev (ge_mem_nhds h)

omit [Supply] in
lemma shrink2 (b : ℝ) : Ev (b * cluster ^ 2 ≤ cluster) := by
  have e : Cv (b * cluster) 0 := by simpa using cluster_cv.const_mul b
  evt [e.ev (ge_mem_nhds zero_lt_one)] with h
  rw [sq, ← mul_assoc]
  exact mul_le_of_le_one_left cluster_pos.le h

lemma regular : ∃ C : ℝ, Ev (Ray.Regular stationI C) :=
  StationBounds.wide_regular .inner

lemma print_short : Ev (∀ i, |printTime i - gateTime| ≤ design.τ/2) := by
  obtain ⟨_, ha, h⟩ := Supply.ink
  evt [h]
  intro i
  obtain ⟨lo, hi⟩ := h.short i
  rw [abs_of_nonneg ((inv_pos.mpr ha).le.trans lo)]
  exact hi.trans (by price only [time_pos])

lemma within_time : Ev (∀ i, |printTime i - gateTime| ≤ design.τ) :=
  print_short.mono fun h i => (h i).trans (half_le_self time_pos.le)

/-! ## Printing frequency window -/

lemma ink_dir_cv : ∃ p, Cv inkLaunchDir p ∧ len p = 1 := by
  obtain ⟨_, _, h⟩ := Supply.ink
  have hu := h.mono fun h => h.shot.unit
  have hd : ordinary.Dom inkLaunchDir 1 := .of_le (by
    evt [hu]
    simpa [hu] using norm_le_len inkLaunchDir)
  obtain ⟨p, hp⟩ := hd.exists_cv
  exact ⟨p, hp, hp.mem_closed (isClosed_eq continuous_len continuous_const) hu⟩

lemma window : Window inkMin := by
  obtain ⟨A, hA, hi⟩ := Supply.ink
  obtain ⟨q, hq, hu⟩ := ink_dir_cv
  obtain ⟨ε, he, B, boosted⟩ := boost temp hu fan_unit radius_pos (C := 100) (by norm_num)
  let w := (ε/A)/2
  have hw : 0 < w := by unfold w; positivity
  have aw : A * (2*w) = ε := by unfold w; field_simp
  apply Classical.epsilon_spec (p := fun w : Set.Ioi (0 : ℝ) => Window w)
  refine ⟨⟨w, hw⟩, B / (A⁻¹ * w), ?_⟩
  evt [hi, shrink2 A, shrink (half_pos he), approach hq (half_pos he),
    temp_ev, near_site he] with hi h hw' hq ht hn
  intro late p hp hm
  let z := inkLaunch late p
  let x := Ray.event gateTime z
  have f := hi.flight late hp
  have low : A⁻¹ * w ≤ len z.2 :=
    (mul_le_mul_of_nonneg_left hm.1 (by positivity)).trans f.freq.1
  have high : len z.2 ≤ ε :=
    f.freq.2.trans ((mul_le_mul_of_nonneg_left hm.2 hA.le).trans_eq aw)
  have pos : 0 < len z.2 := lt_of_lt_of_le (by positivity) low
  have hx := hn x (f.launch.trans h)
  have angle : dist (unit z.2) q ≤ ε := halves (f.angle.trans (h.trans hw')) hq
  obtain ⟨F, hF, hsize, ha⟩ := boosted _ _ (ht x) hx angle _ pos high
  rw [unit, smul_smul, mul_inv_cancel₀ pos.ne', one_smul] at hF
  refine ⟨F, hF, (le_div_iff₀' (by positivity)).mpr ?_, ha⟩
  exact (mul_le_mul_of_nonneg_right low (norm_nonneg _)).trans hsize

end

/-! ## Diagram bounds -/

lemma slot_mono {a b : ℝ} {L} (ha : 0 < a) (hab : a ≤ b) (hs : Slot a L) : Slot b L :=
  ⟨hs.1, Buffers.box ha hab hs.2⟩

section
variable [Epoch] [Supply] {a : ℋ Addr}

omit [Supply] in
lemma at_gate [Cur] {p} (hp : board.HasPort p) :
    p.label ∈ (layout.get p.gate).ports :=
  Finset.mem_union.mpr (hp.imp And.right And.right)

lemma labels_ok : Ev (∀ p, board.HasPort p → (optic.label p).Ok) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
  have hg := get_onBoard (hp.mono fun h => h.gate)
  evt [hp, hg.valid.clear.ok] with hp hk
  exact hk _ (at_gate hp)

lemma labels {p : ℋ Port} (hp : Ev (board.HasPort p)) :
    ∃ C : ℝ, 0 < C ∧ Ev (Slot C (optic.label p)) := by
  have hg := get_onBoard (hp.mono fun h => h.gate)
  obtain ⟨C, hC, h⟩ := hg.valid.room
  refine ⟨C, hC, ?_⟩
  evt [hp, h, labels_ok] with hp h hk
  obtain ⟨_, hr⟩ := h
  obtain ⟨lo, hi, _⟩ := hr.2.2 _ (at_gate hp)
  exact ⟨hk _ hp, lo, hi⟩

def Room [Cur] (a : Addr) (A : ℝ) (L : Label) :=
  Slot A L ∧ ∀ p, board.Regular p → p.gate = a →
    Slot A (optic.label p) ∧ A⁻¹ ≤ dist L.dir (optic.label p).dir

lemma printer_room :
    Ev (∀ p, board.Printing p → Room p.gate 100 (optic.label p)) := by
  evt [print_room, print_label, labels_ok] with h label ok
  intro p hp
  have slot (q) (hq : board.HasPort q) (e : q.gate = p.gate) : Slot 100 (optic.label q) :=
    ⟨ok q hq, Icc_subset_Icc (by norm_num) (by norm_num) (h p hp q hq e.symm).1⟩
  refine ⟨slot p (.inr hp.out) rfl, fun q hq e => ⟨slot q hq.1 e, ?_⟩⟩
  have gap := ((h p hp q hq.1 e.symm).2 (fun he => hq.2 (he ▸ hp))).trans (len3 _)
  rw [dist_comm, dist_eq_norm, label p hp]
  price! only [gap]

lemma free_horn (ha : Ev (a ∈ board.gates)) :
    ∃ A : ℝ, 0 < A ∧ Ev (∃ L, Room a A L ∧ ((board.node a).detect → L = ghost)) := by
  obtain ⟨B, hB, hr⟩ := (get_onBoard ha).valid.room
  obtain ⟨ε, he, hg⟩ := Supply.clear
  let A := max 1 (max (2*B) ε⁻¹)
  have hA : 1 ≤ A := le_max_left ..
  have tab : 2*B ≤ A := (le_max_left _ _).trans (le_max_right ..)
  have tae : ε⁻¹ ≤ A := (le_max_right _ _).trans (le_max_right ..)
  have one : 1 ∈ Icc A⁻¹ A := Buffers.box one_pos hA ⟨by simp, le_rfl⟩
  refine ⟨A, zero_lt_one.trans_le hA, ?_⟩
  evt [ha, hr, hg, labels_ok, design_ok.wired] with ha hr hg ok wire
  obtain ⟨d, hd⟩ := hr
  have gate (p) (hp : board.Regular p) (e : p.gate = a) :
      Slot A (optic.label p) ∧ A⁻¹ ≤ dist d (optic.label p).dir := by
    rw [← e] at hd
    obtain ⟨lo, hi, h⟩ := hd.2.2 _ (at_gate hp.1)
    refine ⟨⟨ok p hp.1, Buffers.box hB (by price only [hB, tab]) ⟨lo, hi⟩⟩, ?_⟩
    have np : ¬(layout.get p.gate).Printing p.label := by
      rw [← wire.printing (Fifth.Layout.get_spec hp.1.gate).1,
        Fifth.Layout.port_get hp.1.gate]
      exact hp.2
    have bound : B⁻¹ ≤ 2 * dist d (optic.label p).dir := by
      rw [dist_comm, dist_eq_norm]; exact (h np).trans (len3 _)
    price only [bound, tab, hB]
  by_cases detector : (board.node a).detect
  · refine ⟨ghost, ⟨⟨ghost_ok, one⟩, fun p hp e => ⟨(gate p hp e).1, ?_⟩⟩, fun _ => rfl⟩
    refine (inv_le (by positivity) tae).trans ?_
    rw [dist_comm, inv_inv]; exact hg p hp.1 (e.symm ▸ detector)
  obtain ⟨L, h, f, rfl⟩ := has_label hd.1
  exact ⟨L, ⟨⟨h, by rwa [f]⟩, gate⟩, fun e => (detector e).elim⟩

omit [Supply] in
lemma regularAim [Cur] {a : Addr} {A C : ℝ} {r : Rack} {u : Knobs}
    (h : Room a A r.horn) (ha : 0 < A) (hac : A ≤ C)
    (hs : ‖r.s u‖ ≤ 1) (hf : Aims (r.F u) design.fan design.gateRadius A)
    {p} (hp : board.Regular p) (e : p.gate = a) :
    C⁻¹ ≤ dist r.horn.dir (optic.label p).dir ∧
      dist (dir (r.ch u) (optic.label p)) design.fan ≤ design.gateRadius :=
  let ⟨hl, gap⟩ := h.2 p hp e
  ⟨(inv_le ha hac).trans gap, hf h.1 hl gap _ _ hs⟩

end

lemma cons_dist (t : ℝ) {n} (x y : X n) : dist (X.cons t x) (X.cons t y) = dist x y := by
  simp [dist_eq_norm, ← X.cons_sub, X.norm_cons]

lemma knob {u : Knobs} (hu : ‖u‖ ≤ 1) (k) : ‖u k‖ ≤ 1 := (norm_le_pi_norm _ k).trans hu

/-! ## Non-printing families -/

section
variable [Epoch] [Supply]

structure Prelude [Cur] (a : Addr) where
  x : X 2 → X 4
  d : X 2 → X 3
  rules {v w} : ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
    x v 0 = gateTime ∧ dist (x v) site ≤ cluster ∧
    len (d w) = 1 ∧ dist (d w) design.fan ≤ cluster ∧
    ∀ p, detAddr p = a → dist (X.tail (x v), d w) (probeRequest p) ≤ cluster ^ 3
  shift (v w) : cluster^4 * dist v w ≤ dist (x v) (x w)
  angle (v w) : cluster^4 * dist v w ≤ 2 * dist (d v) (d w)

lemma prelude (a : ℋ Addr) : Ev (Nonempty (Prelude a)) := by
  let target : ℋ (Ray.Phase 3) := probeRequest (Function.invFun detAddr a)
  obtain ⟨(ht : Ev (len target.2 = 1)), B, h⟩ := probe_request fan_unit (Function.invFun detAddr a)
  evt [ht, h, shrink2 (2*B), shrink (show (0:ℝ) < 1/10 from by norm_num)] with ht h b c
  have cp := cluster_pos
  obtain ⟨s, t, u⟩ : cluster^4 ≤ 1/2 ∧ 4*cluster^4 ≤ cluster^3 ∧ cluster^3 ≤ cluster/2 := by
    price only [cp, c]
  obtain ⟨d, hd, angle⟩ := wiggle ht (by positivity) s
  let y (v : X 2) := target.1 + X.cons 0 (cluster^4 • v)
  refine ⟨⟨fun v => X.cons gateTime (y v), d, ?_, ?_, angle⟩⟩
  · intro v w hv hw
    have close : dist target (X.tail site, design.fan) ≤ cluster/2 := by
      rw [abs_of_nonneg (sq_nonneg _)] at h
      exact h.trans (by price only [b])
    have hv' : dist (y v) target.1 ≤ cluster^3 := by
      unfold y
      rw [dist_eq_norm, add_sub_cancel_left, X.norm_cons, norm_smul_of_nonneg (by positivity)]
      exact max_le (by rw [norm_zero]; positivity) (by price only [cp, hv, t])
    obtain ⟨unit, hw'⟩ := hd w hw
    rw [Prod.dist_eq, max_le_iff] at close
    have dw := hw'.trans t
    refine ⟨rfl, ?_, unit, ?_, fun p e => ?_⟩
    · conv_lhs => rhs; rw [← X.cons_tail site]
      rw [gateTime, cons_dist]
      exact halves (hv'.trans u) close.1
    · exact halves (dw.trans u) close.2
    · have eq : target = probeRequest p := by
        unfold target; rw [← e, Function.leftInverse_invFun detAddr_injective]
      rw [X.tail_cons, ← eq, Prod.dist_eq]
      exact max_le hv' dw
  · intro v w
    rw [cons_dist]
    unfold y
    rw [dist_add_left, cons_dist, dist_eq_norm, dist_eq_norm, ← smul_sub,
      norm_smul_of_nonneg (by positivity)]

variable {C : ℋ ℝ} {a : ℋ Addr}

lemma free (hc : Large C) (ha : Ev (a ∈ board.gates)) (np : Ev (¬ Beam a)) :
    Ev (∃ r, Adjusted C a r) := by
  obtain ⟨A, hA, hr⟩ := free_horn ha
  obtain ⟨ε, he, B, g⟩ := boost temp fan_unit fan_unit radius_pos hA
  evt [hr, np, prelude a, temp_ev, near_site he, shrink he, shrink radius_pos,
    shrink zero_lt_one, hc A, hc (B/ε), hc.within cv_const he]
    with hr np pre temp_v near ce cr c aC bound freq
  obtain ⟨L, hL, hdet⟩ := hr
  obtain ⟨p⟩ := pre
  have frames (v w : X 2) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :=
    g _ _ (temp_v (p.x v)) (near _ (p.rules hv hw).2.1)
      ((p.rules hv hw).2.2.2.1.trans ce) ε he le_rfl
  choose! frame good using frames
  let r : Rack := ⟨L, p.x, fun _ w => ε • p.d w, frame, 0⟩
  have dr (u : Knobs) (hu : ‖u‖ ≤ 1) : unit (r.p u) = p.d (u 1) :=
    (unit_scale _ he).trans (unit_eq (p.rules (knob hu 0) (knob hu 1)).2.2.1)
  refine ⟨r, ⟨?_, fun _ u v => p.shift _ _, fun _ u v hu hv => ?_⟩⟩
  · intro u hu
    obtain ⟨ready, size, aim⟩ := good _ _ (knob hu 0) (knob hu 1)
    obtain ⟨time, near, un, cap, det⟩ := p.rules (knob hu 0) (knob hu 1)
    have Lp : len (r.p u) = ε := by simp [Rack.p, r, len_smul, un, abs_of_pos he]
    have patch : ‖r.s u‖ ≤ 1 := by
      change ‖(0 : X 2) + cluster • u 2‖ ≤ 1
      rw [zero_add, norm_smul_of_nonneg cluster_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) c).trans (knob hu _)
    exact {
      ready := ready
      time := time
      near := near
      horn := slot_mono hA aC hL.1
      size := ((le_div_iff₀' he).mpr size).trans bound
      freq := by rwa [Lp]
      patch := patch
      regular := regularAim hL hA aC patch aim
      probe := fun h => by rw [dr u hu]; exact ⟨hdet h, cap.trans cr, det⟩
      printShot := fun hp e => (np ⟨_, e, hp.printing⟩).elim
    }
  · rw [dr u hu, dr v hv]; exact p.angle _ _

end

/-! ## Printing facts -/

open Tune

def jacD (g : X 4 → Mat 4) (t : ℝ) (z : Ray.Phase 3) (T : ℝ) :=
  frontD g t z T (frontSeed g t z)

lemma det_short {g : X 4 → Mat 4} {d : Passage.Design} {t T : ℝ} {z : Ray.Phase 3}
    (hf : Ray.Flows g 0 t T z) (hz : z.2 ≠ 0) (hs : Passage.Short g d)
    (ht : |T-t| ≤ d.τ) (hl : len z.1 ≤ 0.4) : (jacD g t z T).det ≠ 0 := by
  have h := (hs.good _ _ ht (Ray.dir z) hl (Ray.freq_dir hz)).2
  have hp := inv_pos.mpr (Ray.freq_pos.mpr hz)
  rw [Ray.dir, frontSeed_dil hp.le, frontD_dil hf hp] at h
  exact h

section
open scoped Entries
variable [Epoch]

def shot [Cur] (p : Port) (i : Bool) := inkLaunch i (inkOrder p)

lemma axis_time [Cur] (i) : printAxis i 0 = printTime i :=
  station.orbit.ray_time _

structure Photo [Cur] (A : ℝ) (p : Port) (i : Bool) : Prop where
  ok : InkOK (inkOrder p)
  near : dist (Ray.event gateTime (shot p i)) site ≤ cluster
  cone : dist (unit (shot p i).2) design.ink ≤ design.gateRadius
  freq : Ray.freq (shot p i) ∈ Icc (A⁻¹ * inkMin) (A * (2*inkMin))
  hit : Ray.flow stationI 0 gateTime (printTime i) (shot p i) =
    (X.tail (printAxis i), inkOrder p)
  row (c : Seat) : c.center (optic.label p) = shot p i →
    addrMat c p i 2 = Ray.cov (stationI (printAxis i)) 0 (inkOrder p)
  cross (c : Seat) : c.center (optic.label p) = shot p i →
    ((addrMat c p i).mm (axisJac i)) 2 0 ≤ -(A⁻¹ * inkMin)

lemma radius [Supply] {x : X 4} (h : dist x site ≤ design.gateRadius) : Cyl.rad x < 0.4 := by
  rw [site_eq] at h
  exact (Supply.room.wide.region _ (subset_closure (Supply.room.wide.site x h))).1

lemma site_rad [Supply] : Cyl.rad site < 0.4 :=
  radius (by simpa using radius_pos.le)

lemma formats [Supply] : ∃ A : ℝ, 0 < A ∧ Ev (∀ p i, board.Prints p i → Photo A p i) := by
  obtain ⟨A, hA, h⟩ := Supply.ink
  refine ⟨A, hA, ?_⟩
  evt [h, shrink2 A, shrink (half_pos radius_pos), InkOrders.specs.range,
    Backdrop.metric.regular, Supply.roomEv, within_time] with hi sh cl ho reg g short
  intro p i hp
  obtain ⟨_, reg⟩ := reg
  obtain ⟨ok, l, u⟩ := ho _ hp.printing
  have f := hi.flight i ok
  have near := f.launch.trans sh
  have cone : dist (unit (shot p i).2) design.ink ≤ design.gateRadius :=
    halves (f.angle.trans (sh.trans cl)) hi.shot.cone
  have hf : Ray.freq (shot p i) ∈ Icc (A⁻¹ * inkMin) (A * (2*inkMin)) :=
    ⟨(mul_le_mul_of_nonneg_left l (by positivity)).trans f.freq.1,
      f.freq.2.trans (mul_le_mul_of_nonneg_left u hA.le)⟩
  have ne : (shot p i).2 ≠ 0 :=
    Ray.freq_pos.mp ((mul_pos (inv_pos.mpr hA) inkMin_pos).trans_le hf.1)
  have flows := reg.flows gateTime (printTime i) ne
  have rad : Cyl.rad (Ray.event gateTime (shot p i)) < 0.4 :=
    radius (near.trans (cl.trans (half_le_self radius_pos.le)))
  have det := det_short flows ne g.wide.short (short i) (by
    simpa [Ray.event, Cyl.rad, X.tail_cons] using rad.le)
  let cov := Ray.cov (stationI (printAxis i)) 0 (inkOrder p)
  have row (c : Seat) (e : c.center (optic.label p) = shot p i) :
      addrMat c p i 2 = cov := by
    rw [addrMat, e, printJac_row flows det _ _ (by rw [Seat.proj_last, ← e]; rfl),
      shot, f.hit, pCov, Ray.event]
    show Ray.cov (stationI (X.cons (printTime i) (X.tail (printAxis i)))) _ _ = _
    rw [← axis_time, X.cons_tail]
  refine ⟨ok, near, cone, hf, f.hit, row, fun c e => ?_⟩
  have eq (B : Mat 4) : B.mv (X.cons 1 0) = B.tp 0 := by entries
  rw [Mat.mm_apply, row c e]
  change cov ⬝ᵥ (axisJac i).tp 0 ≤ _
  rw [← eq]
  exact f.cross.trans (neg_le_neg (mul_le_mul_of_nonneg_left l (by positivity)))

end

/-! ## Address via slip -/

lemma signTrim (a b : ℝ) (hb : b < 0) :
    ∃ t : ℝ, |t| ≤ 1/2 ∧ ∀ e, |e| ≤ 1/4 → (-b)/4 ≤ |a + (t+e)*b| := by
  rcases le_total 0 a with h|h
  · refine ⟨-1/2, by norm_num, fun e he => le_trans ?_ (le_abs_self _)⟩
    price only [hb, h, (abs_le.mp he).2]
  · refine ⟨1/2, by norm_num, fun e he => le_trans ?_ (neg_le_abs _)⟩
    price only [hb, h, (abs_le.mp he).1]

section
variable [Epoch] [Cur] {x : X 4} {p : Port} {i : Bool} {F : Mat 4}

lemma address
    {A : ℝ} (hA : 0 < A)
    (hl : (optic.label p).Ok)
    (h : Photo A p i)
    (he : ∀ s, (chair x (optic.label p) F s).center (optic.label p) = shot p i)
    (small : cluster ≤ 1/4) :
    let B := fun s => (addrMat (chair x (optic.label p) F s) p i).mm (axisJac i)
    ∃ t : X 2, ∀ v, ‖v‖ ≤ 1 →
      ‖t + cluster • v‖ ≤ 1 ∧ (A⁻¹ * inkMin)/4 ≤ |B (t + cluster • v) 0 0| := by
  intro B
  have slip (s : X 2) : B s 0 0 = B 0 0 0 + s 0 * B 0 2 0 := by
    simp only [B, addrMat, he, printJac, Mat.mm_assoc]
    rw [Mat.mm_apply, Mat.mm_apply, Mat.mm_apply, chair_row hl]
    simp only [X.tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  have c : B 0 2 0 ≤ -(A⁻¹ * inkMin) := h.cross _ (he _)
  obtain ⟨t, ht, g⟩ := signTrim (B 0 0 0) _ (c.trans_lt
    (neg_lt_zero.mpr (mul_pos (inv_pos.mpr hA) inkMin_pos)))
  refine ⟨fun _ => t, fun v hv => ?_⟩
  have e : ‖cluster • v‖ ≤ 1/4 := by
    rw [norm_smul_of_nonneg cluster_pos.le]
    exact (mul_le_of_le_one_right cluster_pos.le hv).trans small
  constructor
  · exact (norm_add_le _ _).trans
      ((add_le_add
        ((pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun _ => ht) e).trans
          (by norm_num))
  · rw [slip]
    exact le_trans (by price only [c]) (g _ ((norm_le_pi_norm _ 0).trans e))

end

section

variable [Epoch] [Supply]

lemma beamed {C : ℋ ℝ} {a : ℋ Addr}
    (hc : Large C) (ha : Ev (Beam a)) :
    Ev (∃ r, Adjusted C a r) := by
  obtain ⟨A, hA, h⟩ := formats
  obtain ⟨B, frame⟩ := window
  have pos := mul_pos (inv_pos.mpr hA) inkMin_pos
  evt [ha, h, frame, InkOrders.specs.range, printer_room, board_wf, shrink (show (0:ℝ)<1/4 by norm_num),
    hc 100, hc B, hc.below pos, hc.below (div_pos pos (by norm_num : (0:ℝ)<4)), hc (A*(2*inkMin))]
    with ha h frame order label wf small big size low lower hi
  obtain ⟨p, e, i, hp⟩ := ha
  rw [← e]
  have g := h p i hp
  have hl := label p hp.printing
  obtain ⟨F, hf, b, aim⟩ := frame i _ g.ok (order p hp.printing).2
  let z := shot p i
  let x := Ray.event gateTime z
  have he (s) : (chair x (optic.label p) F s).center (optic.label p) = shot p i := by
    rw [Mount.launch hf hl.1.1]
    exact Prod.ext (X.tail_cons gateTime z.1) rfl
  obtain ⟨t, ht⟩ := address hA hl.1.1 g he small
  let r : Rack := ⟨optic.label p, fun _ => x, fun _ _ => z.2, fun _ _ => F, t⟩
  have nd : ¬(board.node p.gate).detect := by rw [wf.not_detector p hp.printing]; simp
  refine ⟨r, ⟨?_, fun h => (h ⟨p, rfl, i, hp⟩).elim, fun h => (nd h).elim⟩⟩
  intro u hu
  obtain ⟨patch, margin⟩ := ht _ (knob hu 2)
  refine {
    ready := hf
    time := rfl
    near := g.near
    horn := slot_mono (by norm_num) big hl.1
    size := b.trans size
    freq := ⟨low.trans g.freq.1, g.freq.2.trans hi⟩
    patch := patch
    regular := regularAim (r := r) (u := u) hl (by norm_num) big patch aim
    probe := fun h => (nd h).elim
    printShot := ?_
  }
  intro q j hq eq
  obtain rfl := wf.print_unique p q hp.printing hq.printing eq.symm
  obtain rfl : i = j := PortDest.print.inj (hp.2.symm.trans hq.2)
  exact ⟨he (r.s u), lower.trans margin⟩

lemma fits : Fits racks := by
  have h : ∃ C : ℝ, 0 < C ∧ Ev (∀ a ∈ board.gates, ∃ r, Adjusted C a r) := by
    apply buffer (P := fun C => ∀ a ∈ board.gates, ∃ r, Adjusted C a r)
    refine fun C hc => Ev.forall_iff.mpr fun a => Ev.imp_iff.mpr fun ha => ?_
    by_cases np : Ev (Beam a)
    · exact beamed hc np
    exact free hc ha (Ev.not_iff.mpr np)
  obtain ⟨C, hc, h⟩ := h
  let j : ℋ (Addr → Rack) := fun a => Classical.epsilon (Adjusted C a)
  apply Classical.epsilon_spec (p := Fits)
  exact ⟨j, C, hc, h.mono fun h a ha => Classical.epsilon_spec (h a ha)⟩

end

/-! ## Seed choice -/

section
open scoped Dominance
variable [Epoch] [Supply]

lemma draw : Draw choice := by
  have hp : K.Bd 0 (Nat.cast (R := ℝ) board.ports.card) := ports_small
  have hg : K.Bd 0 (Nat.cast (R := ℝ) board.gates.card) := gates_small
  have hD : K.Bd 0 (Nat.cast (R := ℝ) (Fintype.card D)) := by
    simp only [D, Row, Fintype.card_prod, Fintype.card_option, Fintype.card_coe,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    dominance! only [hg]
  have hT : K.Bd 0 (Nat.cast (R := ℝ) tests.card) := by
    simp only [tests, tips, Finset.card_product, Finset.card_disjSum, Nat.cast_mul, Nat.cast_add]
    dominance! only [hp, hg]
  apply Classical.epsilon_spec (p := Draw)
  exact ((K.seeds_ball D).and (K.tangent hD (by simp) hT test)).exists

omit [Supply] in
lemma play_ball [Cur] {z : Seed} (hz : ‖z‖ ≤ 1) (a) : ‖play z a‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (norm_le_pi_norm z (row a, k, i)).trans hz

abbrev Setup [Cur] (C : ℝ) (a : Addr) (z : Seed) :=
  SetUp C a (racks a) (play z a)

lemma stable : ∃ C : ℝ, 0 < C ∧ Ev (∀ a ∈ board.gates, Setup C a choice) :=
  let ⟨C, p, h⟩ := fits
  ⟨C, p, (h.and draw.1).mono fun h a ha => (h.1 a ha).works (play_ball h.2 _)⟩

namespace Setup
omit [Supply]
variable [Cur] {C : ℝ} {a : Addr} {z : Seed} (h : Setup C a z)
include h

lemma coframe : Coframe (stationI (install z a).x) (install z a).A :=
  chair_coframe h.ready h.horn.1 _ _

lemma ray {L : Label} (hl : L.Ok) :
    let r := Ray.dir ((install z a).center L)
    Ray.freq r = 1 ∧ Ray.event gateTime r = (install z a).x := by
  refine ⟨dir_unit h.coframe hl, ?_⟩
  have e : (install z a).x 0 = gateTime := h.time
  change X.cons gateTime (X.tail (install z a).x) = _
  rw [← e, X.cons_tail]

lemma ghost_dir (hd : (board.node a).detect) : Ray.dir ((install z a).center ghost) =
    (X.tail (install z a).x, unit ((racks a).p (play z a))) := by
  rw [← (h.probe hd).1, install, Rack.ch, Mount.launch h.ready h.horn.1]
  rfl

end Setup
end

/-! ## Ordinary limits -/

lemma cv_bdd {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {x : ℋ E} {C : ℝ} (h : Ev (‖x‖ ≤ C)) : ∃ p, Cv x p :=
  (show ordinary.Dom x 1 from ⟨C, by simpa⟩).exists_cv

section
variable [Epoch] [Supply] {a : ℋ Addr} {p : ℋ Port}

abbrev Gate (a : ℋ Addr) := Ev (a ∈ board.gates)
abbrev Ported (p : ℋ Port) := Ev (board.HasPort p)
abbrev Detect (a : ℋ Addr) := Ev (a ∈ board.gates ∧ (board.node a).detect)

namespace Gate
variable (ha : Gate a)
include ha

lemma setup : ∃ C : ℝ, 0 < C ∧ Ev (Setup C a choice) :=
  let ⟨C, hc, h⟩ := stable
  ⟨C, hc, (h.and ha).mono fun h => h.1 _ h.2⟩

lemma center : Cv (seat a).x site :=
  let ⟨_, _, h⟩ := ha.setup
  cv_close cluster_cv (h.mono fun g => g.near)

lemma metric : Cv (stationI (seat a).x) (flatI site) :=
  (Backdrop.metric.cv ha.center).val

lemma limits :
    ∃ F L p s, Cv ((racks a).F (play choice a)) F ∧ Cv (racks a).horn L ∧
    L.Ok ∧ Ready (flatI site) p F ∧ Cv (seat a).A (chair site L F s).A := by
  obtain ⟨C, hc, h⟩ := ha.setup
  obtain ⟨F, hF⟩ := cv_bdd (h.mono fun g => g.size)
  obtain ⟨L, ⟨hl, _⟩, hL⟩ := exists_cv_mem (slot_compact hc) (h.mono fun g => g.horn)
  obtain ⟨s, hs⟩ := cv_bdd (h.mono fun g => g.patch)
  obtain ⟨p, hp⟩ := cv_bdd (h.mono fun g => (norm_le_len _).trans g.freq.2)
  have ne : p ≠ 0 := len_pos.mp ((inv_pos.mpr hc).trans_le
    ((hp.post continuous_len.continuousAt).mem_closed isClosed_Icc (h.mono fun g => g.freq)).1)
  have ready := ready_limit temp ne ha.metric hp hF (h.mono fun g => g.ready)
  exact ⟨F, L, p, s, hF, hL, hl, ready, chair_limit hl ready.det_pos.ne' hL hF hs _ (fun _ => site)⟩

lemma coframe : ∃ c : Seat, Cv (seat a).A c.A ∧ Coframe (flatI site) c.A :=
  let ⟨_, _, _, _, _, _, hl, h, cv⟩ := ha.limits
  ⟨_, cv, chair_coframe h hl _ _⟩

lemma freq {L : ℋ Label} {l} (hL : Cv L l) (hl : l.Ok) :
    ∃ d, 0 < d ∧ Cv (Ray.freq ((seat a).center L)) d :=
  let ⟨c, h, g⟩ := ha.coframe
  ⟨_, c.freq_pos g hl, Cv.post (center_limit h hL) continuous_len.continuousAt⟩

end Gate

omit [Supply] in
lemma Ported.gate (h : Ported p) : Gate p.gate := h.mono fun g => g.gate

omit [Supply] in
lemma Detect.gate (h : Detect a) : Gate a := h.mono And.left

lemma Ported.label (h : Ported p) : ∃ L, Cv (optic.label p) L ∧ L.Ok :=
  let ⟨_, hc, hl⟩ := labels h
  let ⟨L, hL, cv⟩ := exists_cv_mem (slot_compact hc) hl
  ⟨L, cv, hL.1⟩

lemma frame_cv (hp : Ev (board.Regular p)) :
    ∃ F, Cv ((seat p.gate).frame (optic.label p)) F ∧
      NullFrame (flatI site) F ∧ 0 < F 0 0 ∧ 0 < F.det ∧
      X.tail ((flatI site).mv (F.tp 0)) ∈ district.corridor site := by
  have hm : Ported p := hp.mono And.left
  obtain ⟨L, hL, hl⟩ := hm.label
  obtain ⟨c, hc, h⟩ := hm.gate.coframe
  refine ⟨_, frame_limit h hl hc hL, c.nullFrame h hl, c.frame_time h hl, c.frame_det h hl, ?_⟩
  obtain ⟨_, _, hs⟩ := hm.gate.setup
  have cone : dist (dir c L) design.fan ≤ design.gateRadius :=
    Cv.mem_closed (dir_limit h hl hc hL) Metric.isClosed_closedBall
      ((hs.and hp).mono fun g => (g.1.regular g.2 rfl).2)
  let z : Ray.Phase 3 := (X.tail site, dir c L)
  have e : Ray.event gateTime z = site := X.cons_tail _
  have near : dist site design.site ≤ design.gateRadius := by simpa [site_eq] using radius_pos.le
  have fan := (Supply.room.wide.fanCone gateTime z (dir_unit h hl) (by rwa [e]) cone).1
  rw [e] at fan
  have pos : 0 < len (c.center L).2 := c.freq_pos h hl
  have g := Supply.room.wide.ok.corridor.smul (Supply.room.wide.site site near)
    (show dir c L ∈ _ from fan) pos
  rw [dir, unit, smul_smul, mul_inv_cancel₀ pos.ne', one_smul] at g
  rw [c.frame_cov h hl]
  exact g

lemma specs : ∃ C : ℝ, 0 < C ∧ Ev (SeatSpecs C) := by
  apply buffer (P := SeatSpecs)
  intro C large
  have gates : Ev (∀ a ∈ board.gates, (‖(seat a).A‖ ≤ C ∧ ‖(seat a).A.inv‖ ≤ C) ∧
      Ray.freq ((seat a).center ghost) ∈ Icc C⁻¹ C) := by
    refine Ev.forall_iff.mpr fun a => Ev.imp_iff.mpr fun (ha : Gate a) => ?_
    obtain ⟨c, hc, h⟩ := ha.coframe
    obtain ⟨_, p, f⟩ := ha.freq cv_const ghost_ok
    exact ((large.above hc.norm).and (large.above (hc.post (Mat.continuousAt_inv h.det_ne)).norm)).and
      (large.within f p)
  have ports : Ev (∀ p, board.HasPort p → Slot C (optic.label p) ∧
      Ray.freq ((seat p.gate).center (optic.label p)) ∈ Icc C⁻¹ C) := by
    refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun (hp : Ported p) => ?_
    obtain ⟨B, b, h⟩ := labels hp
    obtain ⟨_, c, l⟩ := hp.label
    obtain ⟨_, q, f⟩ := hp.gate.freq c l
    exact (((large B).and h).mono fun g => slot_mono b g.1 g.2).and (large.within f q)
  obtain ⟨_, _, h⟩ := stable
  obtain ⟨_, _, photo⟩ := formats
  evt [h, gates, ports, photo, Supply.detector] with h g p f d
  refine {
    time := fun ha => (h _ ha).time
    coframe := fun ha => (h _ ha).coframe
    near := fun ha => (h _ ha).near
    size := fun ha => (g _ ha).1
    label := fun hp => (p _ hp).1
    freq_port := fun hp => (p _ hp).2
    carrier := fun hp => (h _ hp.gate).ray (p _ hp).1.1
    regular := fun hp => ((h _ hp.1.gate).regular hp rfl).2
    printing := ?_
    print_ray := fun hp => ⟨_, (f _ _ hp).ok, ((h _ hp.1.1).printShot hp rfl).1⟩
    freq_probe := fun ha => (g _ ha).2
    probe := fun ha => (h _ ha).ray ghost_ok
    detector := ?_
    request := ?_
  }
  · rintro p ⟨i, hp⟩
    have eq : (seat p.gate).center (optic.label p) = shot p i :=
      ((h _ hp.1.1).printShot hp rfl).1
    rw [eq]; exact (f p i hp).cone
  · intro a ha hd
    rw [seat, (h _ ha).ghost_dir hd]
    exact ((h _ ha).probe hd).2.1
  · intro v
    obtain ⟨m, l⟩ := (d (detAddr v)).mpr ⟨_, rfl⟩
    rw [seat, (h _ m).ghost_dir l]
    exact ((h _ m).probe l).2.2 v rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Jig
