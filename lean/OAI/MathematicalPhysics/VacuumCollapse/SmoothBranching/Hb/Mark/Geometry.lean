module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Reader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Reading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.FramesAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Geometry of markings

Consequences of valid readouts and calibration, and control of the protected rays.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

open MarkKit

/-! ## Reading phases -/

section
variable {c : Cell} {p : ℝ} {g : Met} {s : End} {z : Knob → ℝ} {n : Node}

lemma opening_in {u} {w} (h : InRange z u n w) : opening z u n ∈ Icc 0 w.bound :=
  ⟨div_nonneg (mul_nonneg Real.pi_pos.le h.1) h.2.1.le, h.2.2.le⟩

lemma grad_clock (p z n s) (v : V 4 → ℝ) (y) :
    grad (fun y => withClock p z n s (v y)) y = z (.speed n) • grad v y := by
  simp only [withClock, ← smul_eq_mul, grad_const_smul]
  congr 1
  exact funext fun _ => pd_add_const _

/-- After reading with speed and offset. -/
structure Clocked (c : Cell) (p : ℝ) (g : Met) (s : End) (z : Knob → ℝ) (n : Node)
    (a : Address) (D : ℝ) (w : V 4 → ℝ) (y : V 4) : Prop where
  grad : grad w y = z (.speed n) • cov g (y 0) (a.loaded c p g s D)
  optical : ∀ᶠ x in 𝓝 y, Optical g w x
  cd : ContDiffAt ℝ 2 w y
  direction : a.direction c p g s = normed (sp y, sp (SmoothBranching.grad w y))

lemma clocked [CellAPI] {a D v} (hc : c.Valid p g) (h : a.Reads c p g s D v)
    (hd : D ∈ Icc 0 c.win.bound) (hz : 0 < z (.speed n)) {y} (he : a.event c p g s = y) :
    Clocked c p g s z n a D (fun x => withClock p z n s (v x)) y := by
  have I := hc.facts.visible h.visible
  subst y
  constructor
  · rw [grad_clock, I.grad hd h, Address.event, tx_zero]
  · rw [← I.map_event, eventually_map]
    filter_upwards [I.reads_near h] with b hb
    rw [Optical, grad_clock]
    have ho := (hc.facts.visible hb.visible).optical hd hb
    have hw := (show Wav _ _ from ⟨ho.1,ho.2⟩).smul hz
    exact ⟨hw.null, hw.neg⟩
  · exact contDiffAt_const.mul ((I.cd hd h).add contDiffAt_const)
  · rw [grad_clock, I.grad hd h, sp_smul, cov, sp_wav, Address.event, sp_tx]
    change _ = normed (rescale _ (a.loaded c p g s D))
    rw [normed_rescale hz,
      (hc.facts.good h.visible.valid.good).normed_loaded (h.visible.valid.onClock hd)]

end

/-! ## Basic readouts -/

variable {r : Readout} {j : Job} {g : Met} {z : Knob → ℝ} {u : Node → ℝ}
  {p : Program} {k : MarkKit} {U : Set (V 4)} {m : ℕ}

lemma socket {c : Circuit} {w} (hw : w ∈ c.cords) : w.socket ∈ c.sockets := by
  rw [c.mem_sockets, Cord.cord_socket]
  exact hw

lemma gate_time (g z e a) : gateAt g z e a 0 = z (.gateTime a) := by
  unfold gateAt; split <;> exact tx_zero ..

lemma gate_logic (g z e) {c : Circuit} {a} (ha : a ∈ c.emitters) :
    gateAt g z e a = logicEvent z a :=
  ite_eq_right (c.mem_emitters.mp ha).2

lemma event_time (r : Readout) (j g z w) :
    (r.sample j g z).event w 0 = cordTime z w := by
  cases w
  · exact gate_time ..
  · rw [Sample.event, linkEvent, tx_zero]; rfl

lemma sample_event (r : Readout) (j g z w) :
    (r.sample j g z).event w = eventAt g z r.source w := by cases w <;> rfl

lemma kit_event (k : MarkKit) (j g z u w) :
    (k.sample j g z u).event w = eventAt g z (k.source j g) w :=
  sample_event ..

lemma address_time (h : r.Basic j g z u) {x} (hx : x ∈ j.c.sockets) :
    (r.address x).x.1 = cordTime z x.cord := by
  rw [← event_time r j g, ← h.event _ hx, Address.event, tx_zero]

lemma present [Frame.ReadingAPI] (h : r.Basic j g z u) :
    Frame.Present j.a j.P g r.source :=
  let ⟨_,hr⟩ := h.red
  hr.facts.present

structure Checked (r : Readout) (j : Job) (g : Met) (z : Knob → ℝ)
    (u : Node → ℝ) : Prop where
  job : j.Good
  basic : r.Basic j g z u

namespace Checked
variable (h : Checked r j g z u)
include h

lemma valid {x} (hx : x ∈ j.c.sockets) : (r.socketCell j x).Valid j.P g :=
  h.basic.cell _ (h.job.valid.socket_bridge hx)

variable [CellAPI]

lemma clock {x} (hx : x ∈ j.c.sockets) :
    Clocked (r.socketCell j x) j.P g x.side z (x.bridge j.c) (r.address x)
      (opening z u (x.bridge j.c)) ((r.sample j g z).U x) ((r.sample j g z).event x.cord) :=
  have hn := h.job.valid.socket_bridge hx
  clocked (h.valid hx) (h.basic.reads _ hx) (opening_in (h.basic.range _ hn))
    (h.basic.speed _ hn) (h.basic.event _ hx)

lemma props {x} (hx : x ∈ j.c.sockets) :
    (r.address x).Properties (r.socketCell j x) j.P g x.side :=
  (h.valid hx).facts.good (h.basic.reads _ hx).visible.valid.good

lemma reg {w} (hw : w ∈ j.c.cords) :
    Regular g ((r.sample j g z).event w) := by
  rw [← Cord.cord_socket w, ← h.basic.event _ (socket hw)]
  exact (h.props (socket hw)).regular

lemma sliced {a} (ha : a ∈ j.c.emitters) : Sliced (g (logicEvent z a)) := by
  rw [← gate_logic g z r.source ha]
  exact (h.reg (gate_cord (at_logic ha))).sliced

variable [Frame.ReadingAPI] [FramesAPI]

lemma frames : FramesFacts j g z r.source :=
  FramesAPI.facts (present h.basic) (fun _ => h.sliced) h.basic.frames

lemma regular_base : (r.sample j g z).Regular j.base where
  metric _ hw := h.reg hw
  cd _ hw := (h.reg hw).cd.of_le one_le_two
  time _ _ := gate_time ..
  logic _ ha := gate_logic _ _ _ ha
  tetrad _ ha := h.frames.tetrad ha
  cd_U _ hx := (h.clock hx).cd.of_le one_le_two
  optical _ hx := (h.clock hx).optical
  red ht := by cases ht

lemma geometry : r.Geometry j g z u where
  regular := h.regular_base
  sourceLives := (present h.basic).facts.lives
  redScreen_pos := h.frames.screen_pos
  frame_col _ ha := h.frames.col ha
  write_cov _ ha := h.frames.write_cov ha
  grad_U x hx := by rw [(h.clock hx).grad, event_time]
  direction _ hx := (h.clock hx).direction
  screen_pos _ hx := by rw [← h.basic.event _ hx]; exact (h.props hx).screen

lemma link (h0 : (r.sample j g z).ZeroRows j 0) {e} (he : e ∈ j.c.links) :
    r.direction j g (.link e .unstable) = r.direction j g (.link e .stable) := by
  have hgrad := link_grad h.job.base h.regular_base (rows_base h.job h0) he
  rw [h.geometry.direction _ (link_socket he _), h.geometry.direction _ (link_socket he _)]
  simp only [Socket.cord, Sample.event, hgrad]

end Checked

section
variable [CellAPI] [Frame.ReadingAPI] [FramesAPI]

lemma geometry {j : Job} {r : Readout} {g z u}
    (hj : j.Good) (h : r.Basic j g z u) :
    r.Geometry j g z u :=
  Checked.geometry ⟨hj,h⟩

lemma linkSpin_unit {j : Job} {r : Readout} {g z u}
    (hj : j.Good) (h : r.Basic j g z u)
    (h0 : (r.sample j g z).ZeroRows j 0) {e} (he : e ∈ j.c.links) :
    ‖r.linkSpin j g z e‖ = 1 := by
  let H : Checked r j g z u := ⟨hj,h⟩
  have hu := H.geometry.screen_pos _ (link_socket he .unstable)
  rw [H.link h0 he] at hu
  exact (H.geometry.screen_pos _ (link_socket he _)).norm_ratio hu

lemma represents {j : Job} {r : Readout} {g z u}
    (hj : j.Good) (h : r.Basic j g z u)
    (h0 : (r.sample j g z).ZeroRows j 0) (p) :
    r.Represents j g z (r.update j g z p) where
  compatible _ hk hn := (ite_eq_left ⟨hk,hn⟩).symm
  source := rfl
  bridge _ hn := (ite_eq_left hn).symm
  ray x hx := by
    simp only [Readout.update, ite_eq_left (cord hx)]
    cases x with
    | arm => rfl
    | link e b =>
      cases b
      · rfl
      · exact Checked.link ⟨hj,h⟩ h0 (j.c.link_mem_sockets.mp hx)

lemma solve {j : Job} {k : MarkKit} {m U g z}
    (hw : k.Works j m) (ha : k.Accepts j U g z 0)
    (hd : ∀ n ∈ j.c.nodes, k.detune j g n = 0)
    (he : ∀ r ∈ j.rows, k.eval j g z 0 0 r = 0) (p) :
    k.Mounted j U g z ((k.scan j g z 0).update j g z p) :=
  ⟨ha, ⟨ha.valid, hd, he⟩, represents hw.job ha.valid.basic he p⟩

variable [Frame.ZoomAPI]

lemma regular {j : Job} {r : Readout} {g z u}
    (hj : j.Good) (h : r.Basic j g z u)
    (he : ∀ w ∈ j.c.cords, ContDiffAt ℝ j.depth g ((r.sample j g z).event w))
    (hU : ∀ x ∈ j.c.sockets, ContDiffAt ℝ j.depth
      ((r.sample j g z).U x) ((r.sample j g z).event x.cord))
    (hr : j.tier = .top → Frame.RayReg j.P g r.source j.loss) :
    (r.sample j g z).Regular j := by
  let H : Checked r j g z u := ⟨hj,h⟩
  have hb := H.regular_base
  refine ⟨hb.metric, he, hb.time, hb.logic, hb.tetrad, hU, hb.optical, ?_⟩
  intro ht a ha
  have hg := hr ht
  rw [Job.loss, ite_eq_left ht] at hg
  have h5 : Frame.RayReg j.P g r.source (j.a+5 : ℕ) :=
    hg.mono (lower (by omega))
  have hw := (j.c.mem_writes.mp ha).2
  exact ⟨cd_writePhase hj.depth (present h) (hg.mono (lower (by omega))) hw z,
    (writePhase_facts (present h) h5 hw (h.frames.write _ ha)).zero,
    H.frames.write_grad h5 ha⟩

end

lemma rep_time (hp : r.Represents j g z p) {w} (hw : w ∈ j.c.cords) :
    cordTime z w = p.time w :=
  KnobEq.time hp.compatible hw

lemma address_time_eq (h : r.Basic j g z u) (hp : r.Represents j g z p)
    {x} (hx : x ∈ j.c.sockets) : (r.address x).x.1 = p.time x.cord :=
  (address_time h hx).trans (rep_time hp (cord hx))

lemma event {j : Job} {r : Readout} {g z u p} (h : r.Basic j g z u)
    (hp : r.Represents j g z p) {w} (hw : w ∈ j.c.cords) :
    (r.sample j g z).event w = p.event w := by
  rw [← Cord.cord_socket w, ← h.event _ (socket hw), Address.event, Program.event,
    address_time_eq h hp (socket hw), ← hp.ray _ (socket hw)]
  rfl

lemma update {j : Job} {r : Readout} {g z p} (hp : r.Represents j g z p) :
    r.update j g z p = p := by
  refine Program.ext (funext fun a => ?_) (funext fun n => ?_) (funext fun w => ?_) hp.source <;>
    simp only [Readout.update, ite_eq_right_iff]
  · exact fun ha => hp.compatible _ ha.1 ha.2
  · exact hp.bridge n
  · intro hw; rw [hp.ray _ (socket hw), Cord.cord_socket]

lemma calibrated_base (hj : j.Good) (h : r.Calibrated j g z) : r.Calibrated j.base g z where
  red := h.red
  frames := ⟨h.frames.seed,h.frames.logic,h.frames.write⟩
  margins :=
    let t := h.margins.ordered
    ⟨h.margins.speed, ⟨t.gates,t.ordered,t.links,t.unique,t.apart⟩, h.margins.link,
      fun ht => by cases ht⟩
  cell := h.cell
  range := h.range
  event := h.event
  reads := h.reads
  zero := h.zero
  rows := rows_base hj h.rows

lemma represents_base (h : r.Represents j g z p) : r.Represents j.base g z p :=
  ⟨h.compatible,h.source,h.bridge,h.ray⟩

lemma base {j : Job} {g p} (hm : IsMarked j g p) :
    IsMarked j.base g p ∧ (SpinOK j g p → SpinOK j.base g p) := by
  refine ⟨⟨hm.job.base, fun n hn => ?_, ?_⟩, ?_⟩
  · obtain ⟨b,_,hb⟩ := hm.bridge n hn
    exact ⟨b, fun ht => (by cases ht), hb⟩
  · obtain ⟨z,r,hc,hp⟩ := hm.realized
    exact ⟨z,r,calibrated_base hm.job hc,represents_base hp⟩
  · rintro ⟨z,r,hc,hp,co,sp,sep⟩
    exact ⟨z,r,calibrated_base hm.job hc,represents_base hp,co,sp,sep⟩

/-! ## Evaluating the kit in stages -/

abbrev KitPass (k : MarkKit) (j : Job) (g : Met) (x : Socket) (y : V 4) : Prop :=
  (k.reader x).Pass (k.socketCell j g x) j.P g x.side y

def center (k : MarkKit) (j : Job) (g : Met) (z : Knob → ℝ) : Cord → V 4 :=
  eventAt g z (k.source j g)

structure Prep (k : MarkKit) (j : Job) (U : Set (V 4)) (g : Met)
    (z : Knob → ℝ) (u : Node → ℝ) : Prop where
  works : k.Works j 0
  bridges : k.Bridges j U g
  safe : Frame.Safe j.P g k.seed (k.source j g) (interior U)
  red : Frame.Present j.a j.P g (k.source j g)
  frames : FramesOK j g z (k.source j g)
  speed : ∀ n ∈ j.c.nodes, 0 < z (.speed n)
  range : ∀ n ∈ j.c.nodes, InRange z u n (k.setting n).win
  reader : ∀ x ∈ j.c.sockets, KitPass k j g x (center k j g z x.cord)
  within : ∀ x ∈ j.c.sockets,
    (k.reader x).within (k.socketCell j g x) j.P g x.side (interior U)

lemma prep [Frame.ReadingAPI] (hw : k.Works j m) (ha : k.Accepts j U g z u) :
    Prep k j U g z u :=
  ⟨hw.of_le (Nat.zero_le _),ha.bridges,ha.safe,present ha.valid.basic,
    ha.valid.frames,ha.valid.margins.speed,ha.valid.range,ha.reader,ha.within⟩

lemma valid_cell (hw : k.Works j m) (hb : k.Bridges j U g) {n} (hn : n ∈ j.c.nodes) :
    ((k.setting n).cell g).Valid j.P g :=
  (hw.setting _ hn).valid (hb.pass _ hn)

lemma event_center (k : MarkKit) (j g z u w) :
    (k.sample j g z u).event w = center k j g z w :=
  kit_event ..

namespace Prep
variable (h : Prep k j U g z u)
include h

lemma job : j.Good := h.works.job

lemma node {x} (hx : x ∈ j.c.sockets) : x.bridge j.c ∈ j.c.nodes :=
  h.job.valid.socket_bridge hx

lemma valid {x} (hx : x ∈ j.c.sockets) :
    (k.socketCell j g x).Valid j.P g :=
  valid_cell h.works h.bridges (h.node hx)

lemma center_mem {w} (hw : w ∈ j.c.cords) : center k j g z w ∈ interior U := by
  rw [← Cord.cord_socket w]
  exact within_reader (h.reader _ (socket hw)) (h.within _ (socket hw))

lemma event_mem {w} (hw : w ∈ j.c.cords) : (k.sample j g z u).event w ∈ interior U := by
  rw [event_center]; exact h.center_mem hw

lemma logic_mem {a} (ha : a ∈ j.c.emitters) : logicEvent z a ∈ interior U := by
  rw [← gate_logic g z (k.source j g) ha]
  exact h.center_mem (gate_cord (at_logic ha))

variable [CellAPI]

lemma basic : (k.scan j g z u).Basic j g z u where
  red := ⟨_,h.red⟩
  frames := h.frames
  speed := h.speed
  cell _ := valid_cell h.works h.bridges
  range := h.range
  event _ hx := (h.reader _ hx).event.trans (kit_event ..).symm
  reads _ hx := ((h.valid hx).facts.reader (h.reader _ hx)).reads _

lemma accepts (hm : (k.sample j g z u).Margins j) : k.Accepts j U g z u :=
  ⟨h.bridges,h.safe,h.reader,h.within,h.basic.valid hm⟩

lemma active {x} (hx : x ∈ j.c.sockets) {y} (hp : KitPass k j g x y) :
    k.Active j g z u x y :=
  have hn := h.node hx
  have hc := clocked (h.valid hx) (((h.valid hx).facts.reader hp).reads _)
    (opening_in (h.range _ hn)) (h.speed _ hn) hp.event
  ⟨hp,hc.optical.self_of_nhds,hc.grad,hc.direction⟩

end Prep

section
variable [Frame.ReadingAPI]

lemma event_in {j : Job} {k : MarkKit} {m U g z u}
    (hw : k.Works j m) (ha : k.Accepts j U g z u) {w} (hc : w ∈ j.c.cords) :
    (k.sample j g z u).event w ∈ interior U :=
  (prep hw ha).event_mem hc

end

section
variable [BridgeAPI]

lemma mounted {j : Job} {k : MarkKit} {m U g z p}
    (hw : k.Works j m) (h : k.Mounted j U g z p) :
    IsMarked j g p where
  job := hw.job
  realized := ⟨z,_,h.calibrated,h.represents⟩
  bridge n hn := by
    have hc := h.calibrated.pinned hn
    rw [← h.represents.bridge _ hn, ← hw.tests _ hn]
    exact ⟨_, interior_subset hc.valid.chart.dynamics.tests, hc.valid.bridge hc.zero⟩

end

/-! ## Echoes -/

section
open SmoothBranching.Extensions
open scoped Pointwise
variable {P : ℝ}

lemma subset_echo : U ⊆ echoes P U :=
  fun x hx => ⟨0,x,hx,by simp⟩

lemma echo_repeats : Repeats P (echoes P U) := by
  have e (n : ℤ) : tx (((n + 1 : ℤ) : ℝ)*P) (0 : V 3) = tx (n*P) 0 + tx P 0 := by
    rw [← tx_add, add_zero, Int.cast_add, Int.cast_one, add_mul, one_mul]
  intro y
  constructor
  · rintro ⟨n,x,hx,rfl⟩
    exact ⟨n+1,x,hx,by rw [e, add_assoc]⟩
  · rintro ⟨n,x,hx,h⟩
    exact ⟨n-1,x,hx,add_right_cancel (G := V 4) (b := tx P 0) (by
      rw [add_assoc, ← e, sub_add_cancel, h])⟩

lemma echo_subset {W} (hu : Repeats P W) (h : U ⊆ W) : echoes P U ⊆ W := by
  rintro _ ⟨n,x,hx,rfl⟩
  exact (hu.zsmul n x).mp (h hx)

lemma echo_closed (hc : IsCompact U) : IsClosed (echoes P U) := by
  have e (n : ℤ) : n • tx P (0 : V 3) = tx (n*P) 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]
  have h : echoes P U = U + (AddSubgroup.zmultiples (tx P (0 : V 3)) : Set (V 4)) := by
    ext y
    rw [Set.mem_add]
    constructor
    · rintro ⟨n,x,hx,rfl⟩
      exact ⟨x,hx,_,AddSubgroup.mem_zmultiples_iff.mpr ⟨n,e n⟩,rfl⟩
    · rintro ⟨x,hx,z,hz,rfl⟩
      obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
      rw [e]; exact ⟨n,x,hx,rfl⟩
  rw [h]
  exact AddSubgroup.isClosed_of_discreteTopology.add_left_of_isCompact hc

lemma echo_compact (hc : IsCompact U) (a b : ℝ) :
    IsCompact (echoes P U ∩ {y | y 0 ∈ Icc a b}) := by
  have h : IsCompact ((fun x => tx x.1 (sp x.2)) '' ((Icc a b) ×ˢ U)) :=
    (isCompact_Icc.prod hc).image (continuous_fst.tx continuous_snd.sp)
  refine h.of_isClosed_subset ((echo_closed hc).inter
    (isClosed_Icc.preimage (continuous_apply 0))) ?_
  rintro y ⟨⟨n,x,hx,rfl⟩, hy⟩
  have e := tx_sp (x + tx (n*P) 0)
  rw [sp_add, sp_tx, add_zero] at e
  exact ⟨(_,x),⟨hy,hx⟩,e⟩

end

/-! ## Compact witnesses -/

lemma exhaustion_basis (U : Set (V 4)) : Filter.IsBasis (fun K => IsCompact K ∧ K ⊆ U) Ici where
  nonempty := ⟨_, isCompact_empty, empty_subset _⟩
  inter ha hb :=
    ⟨_,⟨ha.1.union hb.1, union_subset ha.2 hb.2⟩,fun _ h => union_subset_iff.mp h⟩

/-- Testing properties on sufficiently large sets; compact witnesses in `U`. -/
def exhaust (U : Set (V 4)) : Filter (Set (V 4)) := (exhaustion_basis U).filter

lemma exhaust_sub {K} (hc : IsCompact K) (h : K ⊆ U) : ∀ᶠ W in exhaust U, K ⊆ W :=
  (exhaustion_basis U).hasBasis.mem_iff.mpr ⟨K,⟨hc,h⟩,subset_rfl⟩

lemma exhaust_int (hu : IsOpen U) {K} (hc : IsCompact K) (h : K ⊆ U) :
    ∀ᶠ W in exhaust U, K ⊆ interior W :=
  let ⟨_,hc',hi,hs⟩ := exists_compact_between hc hu h
  (exhaust_sub hc' hs).mono fun _ he => hi.trans (interior_mono he)

lemma exhaust_get {A : Set (V 4) → Prop} (h : ∀ᶠ K in exhaust U, A K) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ A K :=
  let ⟨K,⟨hc,hs⟩,ha⟩ := (exhaustion_basis U).hasBasis.mem_iff.mp h
  ⟨K,hc,hs,ha (mem_Ici.mpr le_rfl)⟩

lemma safe_fit {P seed e} (h : Frame.Safe P g seed e (interior U)) :
    ∀ᶠ K in exhaust (interior U), Frame.Safe P g seed e (interior K) := by
  obtain ⟨_,hc,hs,ht⟩ := through_fit (isCompact_closedBall seed (dist e seed))
    continuousOn_id continuousOn_const (fun f hf => (h f hf).1)
  exact (exhaust_int isOpen_interior hc hs).mono fun _ hi f hf =>
    ⟨(ht f hf).mono hi, (h f hf).2⟩

section
variable [CellAPI] [Frame.ReadingAPI]

lemma fit {j : Job} {k : MarkKit} {m U g z u}
    (hw : k.Works j m) (ha : k.Accepts j U g z u) :
    ∃ K, IsCompact K ∧ K ⊆ interior U ∧ k.Accepts j K g z u := by
  have h := prep hw ha
  apply exhaust_get
  refine .of_forall (fun K => @Accepts.mk k j K g z u)
    ⊙ₑ ?_ ⊙ₑ safe_fit ha.safe ⊙ₑ .of_forall (fun _ => ha.reader)
    ⊙ₑ ?_ ⊙ₑ .of_forall (fun _ => ha.valid)
  · refine .of_forall (fun K => @Bridges.mk k j K g ha.bridges.pass) ⊙ₑ ?_
    exact (eventually_all_finset _).mpr fun n hn =>
      exhaust_int isOpen_interior (hw.setting _ hn).compact (ha.bridges.keep _ hn)
  · refine (eventually_all_finset _).mpr fun x hx => ?_
    obtain ⟨_,hc,hs,hb⟩ := reader_fit (h.valid hx) (h.reader _ hx) (h.within _ hx)
    exact (exhaust_int isOpen_interior hc hs).mono fun _ hi => reader_mono hb hi

end

/-! ## Realizations -/

structure Cert (r : Readout) (j : Job) (g : Met) (z : Knob → ℝ) (p : Program) : Prop where
  job : j.Good
  cal : r.Calibrated j g z
  rep : r.Represents j g z p

lemma exists_cert (hm : IsMarked j g p) : ∃ z r, Cert r j g z p :=
  let ⟨z,r,hc,hp⟩ := hm.realized
  ⟨z,r,hm.job,hc,hp⟩

lemma cert (hw : k.Works j m) (h : k.Mounted j U g z p) :
    Cert (k.scan j g z 0) j g z p :=
  ⟨hw.job,h.calibrated,h.represents⟩

/-- Protection out a socket half-ray. -/
def Half (g : Met) (p : Program) (x : Socket) (U : Set (V 4)) : Prop :=
  ∀ t ∈ p.half x, Through g U (p.time x.cord) (p.ray x.cord) t

namespace Cert

variable (h : Cert r j g z p)
include h

lemma basic : r.Basic j g z 0 := h.cal.toValid.basic
lemma checked : Checked r j g z 0 := ⟨h.job,h.basic⟩
lemma periodic : Function.Periodic g (tx j.P 0) := h.basic.periodic
lemma knob : KnobEq j z p.knob := h.rep.compatible

lemma event {w} (hw : w ∈ j.c.cords) :
    (r.sample j g z).event w = p.event w := Mark.event h.basic h.rep hw

lemma red [Frame.ReadingAPI] : Frame.Present j.a j.P g p.source :=
  h.rep.source ▸ present h.basic

variable {x : Socket} (hx : x ∈ j.c.sockets)
include hx

lemma node : x.bridge j.c ∈ j.c.nodes := h.job.valid.socket_bridge hx

lemma pinned : (r.socketCell j x).Pinned j.P g := h.cal.pinned (h.node hx)
lemma bridge : (r.socketCell j x).dir 0 = p.bridge (x.bridge j.c) :=
  h.rep.bridge _ (h.node hx)

lemma reads : (r.address x).Reads (r.socketCell j x) j.P g x.side 0 (r.raw x) := by
  simpa only [opening_zero, Pi.zero_apply] using h.basic.reads _ hx

lemma visible : (r.address x).Visible (r.socketCell j x) j.P g x.side :=
  (h.reads hx).visible

lemma stays : (r.address x).Stays (r.socketCell j x) j.P g x.side :=
  (h.visible hx).valid.stays

lemma at_event : (r.address x).event (r.socketCell j x) j.P g x.side = p.event x.cord :=
  (h.basic.event _ hx).trans (h.event (cord hx))

lemma time : (r.address x).x.1 = p.time x.cord :=
  address_time_eq h.basic h.rep hx

lemma ray : (r.address x).direction (r.socketCell j x) j.P g x.side = p.ray x.cord :=
  h.rep.ray _ hx

lemma half :
    (r.address x).half (r.socketCell j x) j.P g x.side U ↔ Half g p x U := by
  rw [Address.half,h.time hx,h.ray hx]; rfl

lemma unit [CellAPI] : rad (p.ray x.cord).2 = 1 := by
  rw [← h.ray hx]; exact (h.checked.props hx).unit

lemma lives [TailAPI] {t} (ht : t ∈ p.half x) :
    Lives g (p.time x.cord) (p.ray x.cord) t := by
  rw [← h.time hx, ← h.ray hx]
  exact slot_lives (h.pinned hx) (h.stays hx) (by rwa [h.time hx])

lemma samples [TailAPI] :
    Tendsto (fun i : ℤ => pRay g (p.time x.cord) (p.ray x.cord) (i*j.P))
      x.side.towards (𝓝 (p.bridge (x.bridge j.c))) := by
  rw [← h.bridge hx, ← h.time hx, ← h.ray hx]
  exact ((h.pinned hx).tail.stays (h.stays hx)).samples

end Cert

/-! ## Protected rays -/

structure Shield (j : Job) (g : Met) (p : Program) (U : Set (V 4)) : Prop where
  red : Through g U 0 p.source j.P
  bridge : ∀ n ∈ j.c.nodes, Through g U 0 (p.bridge n) j.P
  half : ∀ x ∈ j.c.sockets, Half g p x U

lemma source_mem (c g) (p : Program) (t) :
    Frame.point g p.source t ∈ protectedRays c g p :=
  .inl (.inl ⟨_,rfl⟩)

lemma bridge_mem {c : Circuit} (g) (p : Program) {n} (hn : n ∈ c.nodes) (t) :
    p.bridgePoint g n t ∈ protectedRays c g p :=
  .inl (.inr (mem_iUnion₂_of_mem hn (mem_range_self t)))

lemma socket_mem {c : Circuit} (g) (p : Program) {x} (hx : x ∈ c.sockets) {t}
    (ht : t ∈ p.half x) :
    p.point g x.cord t ∈ protectedRays c g p :=
  .inr (mem_iUnion₂_of_mem hx (mem_image_of_mem _ ht))

lemma protected_subset {c : Circuit} (hr : ∀ t, Frame.point g p.source t ∈ U)
    (hb : ∀ n ∈ c.nodes, ∀ t, p.bridgePoint g n t ∈ U)
    (hs : ∀ x ∈ c.sockets, ∀ t ∈ p.half x, p.point g x.cord t ∈ U) :
    protectedRays c g p ⊆ U := by
  rw [protectedRays, union_subset_iff, union_subset_iff, range_subset_iff,
    iUnion₂_subset_iff, iUnion₂_subset_iff]
  exact ⟨⟨hr, fun n hn => range_subset_iff.mpr (hb n hn)⟩,
    fun x hx => image_subset_iff.mpr (hs x hx)⟩

lemma in_half (p : Program) (x) : p.time x.cord ∈ p.half x := by
  change 0 ≤ signed _ _
  rw [sub_self]; cases x.side <;> simp [signed]

lemma half_ord (p : Program) (x) : (p.half x).OrdConnected := by
  constructor
  intro s hs t ht r hr
  change 0 ≤ signed _ _ at hs ht ⊢
  generalize x.side = side at hs ht ⊢
  cases side
  · exact hs.trans (sub_le_sub hr.1 le_rfl)
  · exact ht.trans (neg_le_neg (sub_le_sub hr.2 le_rfl))

lemma event_mem {c : Circuit} (g) (p : Program) {w} (hw : w ∈ c.cords) :
    p.event w ∈ protectedRays c g p := by
  have h := socket_mem g p (socket hw) (in_half p w.socket)
  rw [Cord.cord_socket, Program.point, ray_self] at h
  exact h

lemma Half.finish {x} (h : Half g p x U) {t} (ht : t ∈ p.half x) :
    p.point g x.cord t ∈ U :=
  (h _ ht).finish

section
variable (hm : IsMarked j g p)
include hm

lemma fixed {n} (hn : n ∈ j.c.nodes) : Frame.Fixed j.P g (p.bridge n) :=
  let ⟨_,_,hb⟩ := hm.bridge _ hn
  ⟨hb.lives, by rw [pRay,hb.fixed,normed_eq hb.unit]⟩

lemma half_of [TailAPI] {x} (hx : x ∈ j.c.sockets)
    (hs : ∀ t ∈ p.half x, p.point g x.cord t ∈ U) : Half g p x U :=
  let ⟨_,_,hc⟩ := exists_cert hm
  fun _ ht => ⟨hc.lives hx ht,
    fun _ hr => hs _ ((half_ord p x).uIcc_subset (in_half p x) ht hr)⟩

variable [Frame.ReadingAPI]

lemma red_of_mark : Frame.Present j.a j.P g p.source :=
  let ⟨_,_,hc⟩ := exists_cert hm
  hc.red

lemma shield [TailAPI] (hs : protectedRays j.c g p ⊆ U) : Shield j g p U where
  red := ⟨(red_of_mark hm).lives, fun _ _ => hs (source_mem ..)⟩
  bridge _ hn := ⟨(fixed hm hn).lives, fun _ _ => hs (bridge_mem g p hn _)⟩
  half _ hx := half_of hm hx fun _ ht => hs (socket_mem g p hx ht)

lemma protected_in_of (hu : Repeats j.P U) (hs : Shield j g p U) :
    protectedRays j.c g p ⊆ U :=
  protected_subset
    (fun t => (loop_through hm.job.1 hm.periodic hu hs.red (red_of_mark hm).fixed t).finish)
    (fun _ hn t =>
      (loop_through hm.job.1 hm.periodic hu (hs.bridge _ hn) (fixed hm hn).fixed t).finish)
    (fun _ hx _ ht => (hs.half _ hx).finish ht)

variable [TailAPI]

omit [Frame.ReadingAPI] in
lemma shield_fit (hu : Repeats j.P U) (hs : Shield j g p U) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ Shield j g p (echoes j.P K) := by
  have loop {e} (h : Through g U 0 e j.P) :
      ∀ᶠ K in exhaust U, Through g (echoes j.P K) 0 e j.P :=
    let ⟨_,hc,hi,ht⟩ := through_one_fit h
    (exhaust_sub hc hi).mono fun _ hv => ht.mono (hv.trans subset_echo)
  apply exhaust_get
  refine .of_forall (fun K => @Shield.mk j g p (echoes j.P K))
    ⊙ₑ loop hs.red
    ⊙ₑ ((eventually_all_finset _).mpr fun _ hn => loop (hs.bridge _ hn))
    ⊙ₑ ((eventually_all_finset _).mpr fun x hx => ?_)
  obtain ⟨_,_,hr⟩ := exists_cert hm
  obtain ⟨_,hc,hi,h⟩ := half_fit hm.job.1 hm.periodic hu
    (hs.bridge _ (hr.node hx)) (hs.half _ hx) (hr.samples hx)
  exact (exhaust_sub hc hi).mono fun _ hv => h _ echo_repeats (hv.trans subset_echo)

lemma echo_fit :
    ∃ K, IsCompact K ∧ echoes j.P (protectedRays j.c g p) = echoes j.P K :=
  let ⟨_,hc,hi,h⟩ := shield_fit hm echo_repeats (shield hm subset_echo)
  ⟨_,hc,Subset.antisymm
    (echo_subset echo_repeats (protected_in_of hm echo_repeats h))
    (echo_subset echo_repeats hi)⟩

end

section
variable [Frame.ReadingAPI] [TailAPI] [CellAPI]

lemma paths {j : Job} {g p} (hm : IsMarked j g p) :
    MarkedPaths j g p := by
  obtain ⟨_,_,hr⟩ := exists_cert hm
  obtain ⟨K,hc,he⟩ := echo_fit hm
  have lb n (hn : n ∈ j.c.nodes) t : Lives g 0 (p.bridge n) t :=
    (loop_through hm.job.1 hm.periodic repeats_univ ⟨(fixed hm hn).lives,fun _ _ => trivial⟩
      (fixed hm hn).fixed t).lives
  refine ⟨hr.red.facts.lives,hr.red,lb,fun _ hx _ => hr.lives hx,?_,?_,?_,?_⟩
  · intro w hw; rw [← Cord.cord_socket w]; exact hr.unit (socket hw)
  · change protectedRays _ _ _ ⊆ {y | Regular g y}
    exact protected_subset (fun _ => (hr.red.facts.lives _).finish.1)
      (fun _ hn _ => (lb _ hn _).finish.1)
      (fun _ hx _ ht => (hr.lives hx ht).finish.1)
  · rw [he]; exact echo_closed hc
  · intro a b; rw [he]; exact echo_compact hc a b

variable [BridgeAPI]

lemma protected_in {j : Job} {k : MarkKit} {m U g z p}
    (hw : k.Works j m) (h : k.Mounted j U g z p) :
    protectedRays j.c g p ⊆ echoes j.P (interior U) := by
  have hr := cert hw h
  apply protected_in_of (mounted hw h) echo_repeats
  have keep n (hn : n ∈ j.c.nodes) :
      interior (k.setting n).keep ⊆ echoes j.P (interior U) :=
    interior_subset.trans ((h.accepts.bridges.keep _ hn).trans subset_echo)
  constructor
  · rw [← hr.rep.source]; exact h.accepts.safe.through.mono subset_echo
  · intro n hn
    rw [← hr.rep.bridge _ hn]
    exact (through_zero (hw.setting _ hn) (h.accepts.bridges.pass _ hn)).mono (keep _ hn)
  · intro x hx
    have hn := hr.node hx
    apply (hr.half hx).mp
    apply slot_through (hr.pinned hx) (hr.stays hx) echo_repeats
    · exact Through.mono (reader_within (h.accepts.reader _ hx) (h.accepts.within _ hx))
        subset_echo
    · intro e hi
      exact (through_inside (hw.setting _ hn) (h.accepts.bridges.pass _ hn) hi).mono (keep _ hn)

end

/-! ## Upper continuity -/

section
variable {ι : Type} {l : Filter ι} {pi : ι → Program}

lemma tendsto_time (hp : Tendsto pi l (𝓝 p)) (w) :
    Tendsto (fun i => (pi i).time w) l (𝓝 (p.time w)) := by
  cases w <;> exact (Program.tendsto_iff.mp hp).1 _

variable {gi : ι → Met} {W : Set (V 4)} {s t : ℝ} {e : Bichar.Phase}
  (hg : TendsMetric j 2 U l gi g)
include hg

lemma segment_open (hs : U ⊆ interior W) (h : Through g U s e t) :
    ∀ᶠ x in l ×ˢ 𝓝 (s,e), Through (gi x.1) W x.2.1 x.2.2 t := by
  have h' := Through.eventually_param (G := fun _ => g) (Gi := fun i _ => gi i)
    (h.mono hs) isOpen_interior
    (fun r hr => (hg.dummy le_rfl (0:ℝ)).plot _ (h.mem r hr))
  have hj : Tendsto Prod.snd (l ×ˢ 𝓝 (s,e)) (𝓝 (s,e)) := tendsto_snd
  exact ((tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds
    (hj.fst_nhds.prodMk_nhds (hj.snd_nhds.prodMk_nhds tendsto_const_nhds)))).eventually h').mono
      fun _ hh => Through.mono hh interior_subset

variable {si : ι → ℝ} {ei : ι → Bichar.Phase}

lemma segment_stays (hu : U ⊆ interior W) (h : Through g U s e t)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) :
    ∀ᶠ i in l, Through (gi i) W (si i) (ei i) t :=
  (tendsto_id.prodMk (hs.prodMk_nhds he)).eventually (segment_open hg hu h)

lemma segment_move (h : Through g U s e t)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) :
    (∀ᶠ i in l, Lives (gi i) (si i) (ei i) t) ∧
    Tendsto (fun i => pRay (gi i) (si i) (ei i) t) l (𝓝 (pRay g s e t)) := by
  obtain ⟨ht,hl,_⟩ := Lives.tends_param (G := fun _ => g) (Gi := fun i _ => gi i)
    h.lives le_rfl (by simp)
    (fun r hr => (hg.dummy le_rfl (0:ℝ)).plot _ (h.mem r hr))
  have hj := (tendsto_id (x := l)).prodMk ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds
    (hs.prodMk_nhds (he.prodMk_nhds (tendsto_const_nhds (x := t)))))
  exact ⟨hj.eventually hl, (cd_normed (n := 1) h.lives.finish.2).continuousAt.tendsto.comp
    (ht.tendsto.comp hj)⟩

end

variable [Frame.ReadingAPI] [TailAPI]

lemma upper {ι : Type} {j : Job} {l : Filter ι} {g : ι → Met} {g₀ p p₀}
    (hm : IsMarked j g₀ p₀)
    (hg : TendsMetric j 2 (protectedRays j.c g₀ p₀) l g g₀)
    (hp : Tendsto p l (𝓝 p₀))
    (hi : ∀ᶠ i in l, IsMarked j (g i) (p i)) (hb : ProgramBundle j l g p p₀)
    {S} (hs : protectedRays j.c g₀ p₀ ⊆ interior S) :
    ∀ᶠ i in l, protectedRays j.c (g i) (p i) ⊆ echoes j.P S := by
  have sh := shield hm subset_rfl
  have hu : protectedRays j.c g₀ p₀ ⊆ interior (echoes j.P S) :=
    hs.trans (interior_mono subset_echo)
  obtain ⟨_,tb,tr,te⟩ := Program.tendsto_iff.mp hp
  suffices H : ∀ᶠ i in l, Shield j (g i) (p i) (echoes j.P S) from
    (hi.and H).mono fun _ h => protected_in_of h.1 echo_repeats h.2
  refine .of_forall (fun i => @Shield.mk j (g i) (p i) _)
    ⊙ₑ segment_stays hg hu sh.red tendsto_const_nhds te
    ⊙ₑ ((eventually_all_finset _).mpr fun n hn =>
      segment_stays hg hu (sh.bridge n hn) tendsto_const_nhds (tb n))
    ⊙ₑ ((eventually_all_finset _).mpr fun x hx => ?_)
  apply bundle_journey hm.job.1 echo_repeats hg.eventuallyPeriodic _ (hb x hx)
  · exact (half_cofinal x.side hm.job.1 (p₀.time x.cord)).mono fun _ hk =>
      segment_stays hg hu (sh.half x hx _ hk) (tendsto_time hp _) (tr _)
  · exact (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)).eventually
      (segment_open hg hu (sh.bridge _ (hm.job.valid.socket_bridge hx)))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark
