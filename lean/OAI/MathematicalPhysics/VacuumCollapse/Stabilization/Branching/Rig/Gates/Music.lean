module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates.Voices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Cell
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRoundProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates

/-!
# The strong optical program

Record the winning marks as an Hb program, including all the first-order
rows. The record varies continuously on the win set. We strip inactive
coordinates as needed (the solver and player only promise continuity on
the active ones); we don't need continuous choice of clocks or cells to
verify the readings.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal proofs in a common setup.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates

open Set Filter Cal SmoothBranching.Geometry SmoothBranching.Code SmoothBranching.Rig.Strong SmoothBranching.Bichar
open SmoothBranching.Hb hiding Phase
open scoped Topology Matrix Matrix.Norms.Elementwise
sb_fix_matrix

def linkBeat (τ : Tune) (e : Link) : Tick := ⟨.path (.link e) 0, τ.lo (.link e) 0⟩

lemma linkStep {τ : Tune} (h : τ.toScore.Good) {e : Link} (he : e ∈ τ.c.links) :
    τ.Step (linkBeat τ e) :=
  ⟨τ.c.link_mem_cords.mpr he, le_rfl, lt_add_of_pos_right _ (by have := h.length; omega)⟩

/-- One play. -/
structure Leaf where
  s : Shell
  p : Player
  B : Settle
  d : Desk

/-- Raw frames and seed. -/
structure Palette where
  A : Frames
  init : Fin 3 → V 4

def job (D : Reel) (τ : Tune) : Job := ⟨τ.c, D.d, .base, τ.P, D.φ.θ.a, false⟩

namespace Palette

variable (P : Palette) (D : Reel) (τ : Tune) (s : Shell)

def seed : Spin.Pair :=
  Spin.init (s.i (redEvent s 0)) (s.red 0).2 (P.init 0) (P.init 1) (P.init 2)

def screen (t : ℝ) : Spin.Pair :=
  Spin.moved s.i 0 (s.red 0) t (P.seed s)

def gate (l : Gate) : V 4 :=
  if l.Emits then tx (τ.gateTime D.w l) 0 else redEvent s (τ.gateTime D.w l)

def glass (l : Gate) : Mat 4 4 :=
  let G := s.i (gate D τ s l)
  let t := τ.gateTime D.w l
  if l.Emits then Spin.repair G (P.A l)
  else Spin.frame G (s.red t).2 ((P.A l).col 0) (P.screen s t)

def want (a : Arm) : V 3 := demand (P.glass D τ s a.gate) (D.d.normal a)

def card (L : Leaf) : Scorecard where
  p := L.p
  g := L.s.i
  want := P.want D τ L.s
  target l :=
    if l.Emits then placeKey l L.d
    else L.B.f.x l - (L.s.red (τ.gateTime D.w l)).1
  seat e := L.B.slots (linkBeat τ e) 0

structure OK : Prop where
  time : (Cone.ofSlice (s.i (redEvent s 0))).time (P.init 0)
  seed : Spin.InitOK (s.i (redEvent s 0)) (s.red 0).2 (P.init 0) (P.init 1) (P.init 2)
  logic {l} : l ∈ τ.c.emitters → Spin.RepairOK (s.i (gate D τ s l)) (P.A l)
  write {l} : l ∈ τ.c.writes →
    (Cone.ofSlice (s.i (gate D τ s l))).time ((P.A l).col 0)
  lens {l} : l ∈ τ.c.gates → Lens (s.i (gate D τ s l)) (P.glass D τ s l)

variable (L : Leaf) (m : Medal) (o : Node → Hb.End → ℝ)

def knobs : Knob → ℝ
  | .speed j => if j ∈ τ.c.nodes then m.speed j else 0
  | .linkTime e => if e ∈ τ.c.links then L.B.slots (linkBeat τ e) 0 else 0
  | .linkPos e i => if e ∈ τ.c.links then (m.cord (.link e)).1 i else 0
  | .offset j s => o j s
  | .x e i v => if e ∈ τ.c.links then
      L.p.T (linkBeat τ e) (fun k => if v = {k} then 1 else 0) i else 0
  | .gateTime l => τ.gateTime D.w l
  | .frame l i j => P.A l i j
  | .init i j => P.init j i
  | _ => 0

def music : Program where
  knob := P.knobs D τ L m 0
  bridge j := if j ∈ τ.c.nodes then m.bridge j else 0
  ray w := if w ∈ τ.c.cords then normed (m.cord w) else 0
  source := L.s.red 0

lemma compatible :
    Compatible (job D τ) (P.music D τ L m) (P.knobs D τ L m o) := by
  intro k _ hk
  cases k <;> first | rfl | exact absurd trivial hk

lemma speed {j} (hj : j ∈ τ.c.nodes) :
    P.knobs D τ L m o (.speed j) = m.speed j :=
  ite_eq_left hj

end Palette

open Palette

variable [SiteCore]

/-- The program associated to a win: basic internal hypotheses. -/
structure Recital (P : Palette) (D : Reel) (τ : Tune) (L : Leaf) (m : Medal) (η : ℝ) : Prop where
  design : D.d.Good τ.c D.Λ
  head : Header D.φ L.B.R L.s
  period : L.s.P = τ.P
  timing : τ.Good
  a : τ.a < 1/2
  b : τ.b < 1
  times {l} : l ∈ τ.c.gates → τ.gateTime D.w l ∈ Ioo 0 τ.P
  order {l l'} : l ∈ τ.c.gates → l' ∈ τ.c.gates → D.d.order l < D.d.order l' →
    τ.gateTime D.w l < τ.gateTime D.w l'
  ok : P.OK D τ L.s
  opens : L.p.Opens L.B.m τ D.w L.B.f L.B.g
  player : L.p.Valid τ L.s.i
  logic {l} : l ∈ τ.c.gates → l.Emits → L.B.f.x l = 0
  parking : L.p.Parking τ L.B.slots
  positions : L.p.Positions τ L.B.g
  gold : m.Gold τ (P.card D τ L) D.Λ η

namespace Recital

variable {P : Palette} {D : Reel} {τ : Tune} {L : Leaf} {m : Medal} {η : ℝ}
  (h : Recital P D τ L m η)
include h
variable {e : Link} {a : Arm} {w : Cord}

lemma good : (job D τ).Good := ⟨h.timing.P_pos, _, h.design⟩

lemma opened (ha : a ∈ τ.c.arms) : L.p.z (τ.gate a 0) = gate D τ L.s a.gate := by
  rw [h.opens.gate ha]
  simp only [Int.cast_zero, zero_mul, add_zero]
  have l := (τ.c.mem_arms.mp ha).1
  unfold gate
  split
  · rename_i hl; rw [h.logic l hl]
  · rename_i hl
    have e := h.gold.target a.gate l
    simp only [card, hl, ite_false, sub_eq_zero] at e
    rw [e]
    rfl

lemma asked (ha : a ∈ τ.c.arms) :
    m.cord (.arm a) = (sp (gate D τ L.s a.gate), P.want D τ L.s a) := by
  rw [h.gold.gate a ha, ← h.opened ha]
  rfl

lemma gate_time (ha : a ∈ τ.c.arms) : L.p.stamp (τ.gate a 0) = τ.gateTime D.w a.gate := by
  simp [Drum.stamp, h.opens.gate ha]

lemma step (he : e ∈ τ.c.links) : τ.Step (linkBeat τ e) := linkStep h.timing.score he

lemma cord_ne (hw : w ∈ τ.c.cords) : (m.cord w).2 ≠ 0 := by
  cases w with
  | arm a =>
    have ha := τ.c.arm_mem_cords.mp hw
    rw [h.asked ha]
    exact (h.ok.lens (τ.c.mem_arms.mp ha).1).demand_ne (arm_null h.design ha)
  | link e =>
    exact (h.gold.path _ hw _ (h.step (τ.c.link_mem_cords.mp hw)).leg).1.start.2

lemma matches_program : Matches τ (P.card D τ L) m (P.music D τ L m) where
  time {w} hw := by
    cases w with
    | arm a => exact (h.gate_time (τ.c.arm_mem_cords.mp hw)).symm
    | link e => exact ite_eq_left (τ.c.link_mem_cords.mp hw)
  ray hw := ite_eq_left hw
  bridge hj := ite_eq_left hj

variable (o : Node → Hb.End → ℝ)

lemma knob_time (hw : w ∈ τ.c.cords) :
    cordTime (P.knobs D τ L m o) w = (P.card D τ L).time τ w := by
  rw [← h.matches_program.time hw]
  cases w <;> rfl

lemma link (he : e ∈ τ.c.links) :
    linkEvent (P.knobs D τ L m o) e =
      tx ((P.card D τ L).time τ (.link e)) (m.cord (.link e)).1 := by
  simp only [linkEvent, Palette.knobs, he, ite_true]
  rfl

section
open scoped SmoothBranching.Ultra.UPar
variable [HeaderFace]

lemma point (t : ℝ) : Frame.point L.s.i (L.s.red 0) t = redEvent L.s t := by
  unfold Frame.point redEvent
  rw [← pRay_fst, h.head.pRay_red]

lemma at_gate (l : Gate) :
    gateAt L.s.i (P.knobs D τ L m o) (L.s.red 0) l = gate D τ L.s l := by
  simp only [gateAt, gate, Gate.Emits, h.point, Ne, ite_not]
  rfl

lemma event (r : Readout) (hr : r.source = L.s.red 0) (hw : w ∈ τ.c.cords) :
    (r.sample (job D τ) L.s.i (P.knobs D τ L m o)).event w =
      tx ((P.card D τ L).time τ w) (m.cord w).1 := by
  cases w with
  | link _ => exact h.link o (τ.c.link_mem_cords.mp hw)
  | arm a =>
    have ha := τ.c.arm_mem_cords.mp hw
    change gateAt _ _ r.source a.gate = tx (L.p.stamp _) _
    rw [hr, h.at_gate, h.asked ha, ← h.opened ha]
    exact (tx_sp _).symm

lemma frame (l : Gate) :
    gateFrame L.s.i (P.knobs D τ L m o) (L.s.red 0) l = P.glass D τ L.s l := by
  have screen (t : ℝ) : redScreen L.s.i (P.knobs D τ L m o) (L.s.red 0) t = P.screen L.s t := by
    dsimp only [redScreen, seedScreen]
    rw [show P.knobs D τ L m o .initTime = 0 from rfl, h.point, ray_self]
    rfl
  have et (t : ℝ) (G) : tang G (L.s.red t).2 = tang G (ray L.s.i 0 (L.s.red 0) t).2 := by
    conv_lhs => rw [← h.head.pRay_red 0]
    exact tang_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr (h.head.lives_red 0 t).finish.2))
  simp only [gateFrame, h.at_gate, glass, Gate.Emits, Ne, ite_not, screen, Spin.frame, Spin.adjust, et]
  rfl

lemma framesOK : FramesOK (job D τ) L.s.i (P.knobs D τ L m o) (L.s.red 0) where
  seed := by
    dsimp only
    rw [show P.knobs D τ L m o .initTime = 0 from rfl, h.point, ray_self]
    exact ⟨h.ok.time, h.ok.seed⟩
  logic l hl := by rw [h.at_gate]; exact h.ok.logic hl
  write l hl := by rw [h.at_gate]; exact h.ok.write hl

/-! ### Slot clock realization at a win -/

lemma cell [Skill] [SkillAPI] (j : Node) (hj : j ∈ τ.c.nodes) :
    ∃ c : Cell, c.Pinned τ.P L.s.i ∧ c.dir 0 = m.bridge j := by
  obtain ⟨b, hb⟩ := h.gold.atBridge j hj
  have cd : ContDiff ℝ 60 L.s.i :=
    h.head.cd_i.of_le (by exact_mod_cast (show 60 ≤ D.φ.j from by upar at h.head.farm.turf.tower))
  obtain ⟨y, w, -, -, -, -, -, p, r, z⟩ := SkillAPI.build (U := univ) (tests := univ) 0 hb (by simp)
    ((h.gold.through j hj).mono fun _ _ => cd.contDiffAt)
    ((h.gold.through j hj).mono (by simp)) univ_mem
  exact ⟨_, ⟨w.valid p, z, h.period ▸ h.head.frame_red.periodic⟩, r⟩

omit [SiteCore] [HeaderFace] h in
private lemma branch [CellAPI] {c : Cell} {p : ℝ} {g : Met}
    (hc : c.Valid p g) {a : Address} {s : Hb.End} (ha : a.Visible c p g s) :
    ∃ v, a.Reads c p g s 0 v := by
  have stay : a.within c p g s (interior univ) := ⟨ha.valid.good.lives, fun _ _ => by simp⟩
  obtain ⟨_, r, -, e⟩ := (hc.facts.visible ha).exists_reader stay
  exact ⟨_, e ▸ (hc.facts.reader r).reads 0⟩

structure Played (P : Palette) (D : Reel) (τ : Tune) (L : Leaf) (m : Medal)
    (o : Node → Hb.End → ℝ) (r : Readout) : Prop where
  basic : r.Basic (job D τ) L.s.i (P.knobs D τ L m o) 0
  zero (j) : j ∈ τ.c.nodes → (r.cell j).chart.d = 0
  represents : r.Represents (job D τ) L.s.i (P.knobs D τ L m o) (P.music D τ L m)
  value {x} : x ∈ τ.c.sockets →
    let s := r.sample (job D τ) L.s.i (P.knobs D τ L m o)
    s.U x (s.event x.cord) = 0
  cord {x} : x ∈ τ.c.sockets →
    rescale (m.speed (x.bridge τ.c))
      ((r.address x).loaded (r.socketCell (job D τ) x) τ.P L.s.i x.side 0) = m.cord x.cord

lemma played [Skill] [SkillAPI] [CellAPI] :
    ∃ o r, Played P D τ L m o r := by
  choose! c hc via using h.cell
  choose! o ho using fun j hj => h.gold.reads j hj (c j) (hc j hj) (via j hj)
  have node {x} (hx : x ∈ τ.c.sockets) := h.design.valid.socket_bridge hx
  choose! a time vis value launch using fun x hx => ho _ (node hx) x hx rfl
  choose! v reads using fun x hx => branch (hc _ (node hx)).valid (vis x hx)
  let r : Readout := ⟨L.s.red 0, c, a, v⟩
  have event {x} (hx : x ∈ τ.c.sockets) :
      (a x).event (c (x.bridge τ.c)) τ.P L.s.i x.side =
        (r.sample (job D τ) L.s.i (P.knobs D τ L m o)).event x.cord := by
    rw [h.event o r rfl (τ.c.mem_sockets.mp hx), Address.event, time x hx, ← launch x hx]
    rfl
  refine ⟨o, r, ⟨⟨?_, h.framesOK o, ?_, fun j hj => (hc j hj).valid, ?_, fun _ hx => event hx, ?_⟩,
    fun j hj => (hc j hj).zero, ⟨P.compatible D τ L m o, rfl, ?_, ?_⟩, ?_, fun hx => launch _ hx⟩⟩
  · exact ⟨_, show Frame.Red _ τ.P _ _ _ from h.period ▸ h.head.frame_red⟩
  · intro j hj; rw [P.speed _ _ _ _ _ hj]; exact h.gold.speed j hj
  · intro j hj
    simpa [InRange] using (hc j hj).valid.chart.bound
  · intro x hx; rw [opening_zero, Pi.zero_apply]; exact reads x hx
  · intro j hj; rw [h.matches_program.bridge hj]; exact via j hj
  · intro x hx
    rw [h.matches_program.ray (τ.c.mem_sockets.mp hx), ← launch x hx,
      normed_rescale (h.gold.speed _ (node hx))]
    have cv := (hc _ (node hx)).valid
    have ok := (vis x hx).valid
    exact ((cv.facts.good ok.good).normed_loaded (ok.onClock ⟨le_rfl, cv.chart.bound.le⟩)).symm
  · intro x hx
    dsimp only
    rw [← event hx]
    dsimp only [Readout.sample, withClock, r]
    rw [(reads x hx).eq]
    exact mul_eq_zero_of_right _ (value x hx)

section
variable {o} [MarkAPI] {r : Readout} (p : Played P D τ L m o r)
include p

lemma grad_row {x} (hx : x ∈ τ.c.sockets) :
    let s := r.sample (job D τ) L.s.i (P.knobs D τ L m o)
    grad (s.U x) (s.event x.cord) =
      cov L.s.i ((P.card D τ L).time τ x.cord) (m.cord x.cord) := by
  have hj := h.design.valid.socket_bridge hx
  dsimp only
  rw [(MarkAPI.geometry h.good p.basic).grad_U x hx, h.knob_time o (τ.c.mem_sockets.mp hx),
      opening_zero, Pi.zero_apply, ← p.cord hx]
  rw [show (job D τ).c = τ.c from rfl, P.speed _ _ _ _ _ hj]
  exact (wav_smul _ _ (h.gold.speed _ hj).le).symm

variable [ReadingAPI]

lemma rows : (r.sample (job D τ) L.s.i (P.knobs D τ L m o)).ZeroRows (job D τ) 0 := by
  change Sample.ZeroRows _ (job D τ).base _
  apply ReadingAPI.mk_base h.good (MarkAPI.geometry h.good p.basic).regular (fun _ => p.value)
  · intro e he
    have grad_e (s) := h.grad_row p (x := .link e s) (τ.c.link_mem_sockets.mpr he)
    exact (grad_e .unstable).trans (grad_e .stable).symm
  · intro a ha
    have g := h.grad_row p (τ.c.arm_mem_sockets.mpr ha)
    change grad ((r.sample (job D τ) L.s.i (P.knobs D τ L m o)).U _)
      ((r.sample (job D τ) L.s.i (P.knobs D τ L m o)).gate a.gate) = cov _ (L.p.stamp _) (m.cord (.arm a)) at g
    rw [g, h.asked ha]
    have time : L.p.stamp (τ.gate a 0) = gate D τ L.s a.gate 0 := by rw [Drum.stamp, h.opened ha]
    dsimp only [Readout.sample, cov]
    rw [time, tx_sp, show r.source = L.s.red 0 from p.represents.source, h.frame]
    exact (h.ok.lens (τ.c.mem_arms.mp ha).1).read (arm_null h.design ha)

lemma fderiv_link (he : e ∈ τ.c.links) (y : V 3) :
    fderiv ℝ ((r.sample (job D τ) L.s.i (P.knobs D τ L m o)).linkCoords D.d e) 0 y =
      tx ((m.cord (.link e)).2 ⬝ᵥ y) (L.p.T (linkBeat τ e) y) := by
  let s := r.sample (job D τ) L.s.i (P.knobs D τ L m o)
  have X : Matrix.of (fun i k => s.z (.x e i {k})) =
      LinearMap.toMatrix' (L.p.T (linkBeat τ e)).toLinearMap := by
    ext i k
    have hv : (fun k' => if ({k} : DKey 3) = {k'} then 1 else 0) = (Pi.single k 1 : V 3) := by
      ext l
      simp [Pi.single_apply, eq_comm]
    simp only [s, Readout.sample, Matrix.of_apply, Palette.knobs, he, ite_true, hv, LinearMap.toMatrix'_apply]
    rfl
  have row : grad (s.U (.link e .stable)) (linkEvent s.z e) = _ :=
    h.grad_row p (x := .link e .stable) (τ.c.link_mem_sockets.mpr he)
  refine (ReadingAPI.fderiv_linkCoords (s := s) h.good
    (MarkAPI.geometry h.good p.basic).regular he y).trans ?_
  rw [row, X, LinearMap.toMatrix'_mulVec, cov, sp_wav]
  rfl

end
end

lemma slot_inside {t} (ht : τ.Step t) (k : Fin 8) :
    L.B.slots t k ∈ Ioo (L.p.stamp t) (L.p.stamp t.succ) := by
  have s := abs_le.mp (h.parking.mid ht k)
  have l := mul_lt_mul_of_pos_right h.a (sub_pos.mpr (h.player.lt ht.leg))
  unfold Drum.duration at s
  constructor <;> linarith [s.1, s.2]

lemma link_time (he : e ∈ τ.c.links) :
    P.knobs D τ L m o (.linkTime e) = L.B.slots (linkBeat τ e) 0 := ite_eq_left he

lemma gate_slot {t l} (ht : τ.Step t) (k : Fin 8) (hl : l ∈ τ.c.gates) :
    τ.b ^ 400 ≤ |L.B.slots t k - τ.gateTime D.w l| := by
  have ha : Arm.into ⟨l, 0⟩ ∈ τ.c.arms := τ.c.mem_arms.mpr ⟨hl, fun e => by cases e⟩
  exact h.gate_time ha ▸ h.parking.away ht (h.timing.score.gate_post ha 0) k

lemma ordered : Hb.Ordered (job D τ) (P.knobs D τ L m o) where
  gates _ hl := h.times hl
  ordered _ hl _ hl' := h.order hl hl'
  links e he := by
    rw [h.link_time o he]
    have st := h.step he
    have lo := h.positions.here st.leg.start ((h.timing.score.here_path st.leg.start).mpr rfl)
    have hi := h.positions.here st.leg.finish ((h.timing.score.here_path st.leg.finish).mpr rfl)
    have t := h.slot_inside st 0
    exact ⟨lo.1.trans_lt t.1, t.2.trans hi.2⟩
  unique e he f hf eq := by
    dsimp only at eq
    rw [h.link_time o he, h.link_time o hf] at eq
    have t := (h.parking.sep (k := 0) (k' := 0) (h.step he) (h.step hf) (by
      rw [eq, sub_self, abs_zero]; exact pow_pos h.timing.b_pos _)).1
    exact Cord.link.inj (Row.path.inj (congrArg Tick.row t)).1
  apart l hl e he := by
    rw [h.link_time o he]
    exact Ne.symm <| sub_ne_zero.mp <| abs_pos.mp <|
      (pow_pos h.timing.b_pos _).trans_le (h.gate_slot (h.step he) 0 hl)

/-- Spacetime slice coordinates supplied at links are nonsingular. -/
def Keeps (τ : Tune) (L : Leaf) (m : Medal) : Prop :=
  ∀ e ∈ τ.c.links, ∀ y : V 3, tx ((m.cord (.link e)).2 ⬝ᵥ y) (L.p.T (linkBeat τ e) y) = 0 → y = 0

theorem isMarked [HeaderFace] [ReadingAPI] [MarkAPI] [Skill] [SkillAPI] [CellAPI]
    (k : Keeps τ L m) : IsMarked (job D τ) L.s.i (P.music D τ L m) := by
  obtain ⟨o, r, p⟩ := h.played
  refine ⟨h.good, ?_, _, r, ⟨p.basic.valid ?_, p.zero, h.rows p⟩, p.represents⟩
  · intro j hj
    rw [h.matches_program.bridge hj]
    exact (h.gold.atBridge j hj).imp fun _ h => ⟨(fun e => by cases e), h⟩
  refine ⟨p.basic.speed, h.ordered o, fun e he => ?_, fun E => by cases E⟩
  let f := (fderiv ℝ ((r.sample (job D τ) L.s.i (P.knobs D τ L m o)).linkCoords D.d e) 0).toLinearMap
  have i : Function.Injective f :=
    LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr fun y r => k e he y ((h.fderiv_link p he y).symm.trans r)
  exact ⟨i, LinearMap.injective_iff_surjective.mp i⟩

end Recital

theorem continuous_music {P : Palette} {D : Reel} {τ : Tune} {K W : Set Desk}
    {L : Desk → Leaf} {m : Desk → Medal} {η : ℝ}
    (h : ∀ x ∈ W, Recital P D τ (L x) (m x) η)
    (sub : W ⊆ K)
    (fam : Drum.Family (fun x => (L x).p.toDrum) K τ)
    (seat : ∀ e ∈ τ.c.links, ContinuousOn (fun x => (P.card D τ (L x)).seat e) K)
    (source : ContinuousOn (fun x => (L x).s.red 0) K)
    (medal : Medal.Family τ m W) :
    ContinuousOn (fun x => P.music D τ (L x) (m x)) W := by
  intro x hx
  refine Program.tendsto_iff.mpr ⟨?_, ?_, ?_, source.mono sub x hx⟩
  · intro k
    cases k with
    | linkTime e =>
      dsimp only [music, Palette.knobs]
      by_cases he : e ∈ τ.c.links
      · simp only [ite_eq_left he]; exact (seat e he).mono sub x hx
      · simp only [ite_eq_right he]; exact tendsto_const_nhds
    | speed j =>
      dsimp only [music, Palette.knobs]
      by_cases hj : j ∈ τ.c.nodes
      · simp only [ite_eq_left hj]; exact medal.speed j hj x hx
      · simp only [ite_eq_right hj]; exact tendsto_const_nhds
    | linkPos e i =>
      dsimp only [music, Palette.knobs]
      by_cases he : e ∈ τ.c.links
      · simp only [ite_eq_left he]
        exact tendsto_pi_nhds.mp (medal.cord _ (τ.c.link_mem_cords.mpr he) x hx).fst i
      · simp only [ite_eq_right he]; exact tendsto_const_nhds
    | x e i v =>
      dsimp only [music, Palette.knobs]
      by_cases he : e ∈ τ.c.links
      · simp only [ite_eq_left he]
        apply tendsto_pi_nhds.mp _ i
        exact ((fam.T ((h x hx).step he).leg.start).mono sub x hx).clm_apply continuousWithinAt_const
      · simp only [ite_eq_right he]; exact tendsto_const_nhds
    | _ => exact tendsto_const_nhds
  · intro j
    dsimp only [music]
    by_cases hj : j ∈ τ.c.nodes
    · simp only [ite_eq_left hj]; exact medal.bridge j hj x hx
    · simp only [ite_eq_right hj]; exact tendsto_const_nhds
  · intro w
    dsimp only [music]
    by_cases hw : w ∈ τ.c.cords
    · simp only [ite_eq_left hw]
      exact (cd_normed (n := 0) ((h x hx).cord_ne hw)).continuousAt.tendsto.comp (medal.cord w hw x hx)
    · simp only [ite_eq_right hw]; exact tendsto_const_nhds

/-! ## Room for hinges and spare observations -/

def floorplan (τ : Tune) (p : Player) : Set (V 4) := {x | ∃ k, τ.Spot k ∧ x = p.z k}

structure Lawn (D : Reel) (τ : Tune) (L : Leaf) (q : Program) (w : ℝ)
    (Y : Set (V 4)) : Prop where
  subset : floorplan τ L.p ⊆ Y
  periodic : Function.Periodic (· ∈ Y) (tx τ.P 0)
  tube : ∀ y ∈ Y, rad (sp y) < w
  separated : Y.Pairwise (fun y z => τ.b ^ 500 < dist y z)
  spare : Mirror.Spare τ.c L.s.i q {z | rad (sp z) < w ∧ ∀ y ∈ Y, τ.b ^ 500 < dist z y}
  hinges : ∀ j ∈ τ.c.nodes, ∃ v : Vertex,
    v.x ∈ Y \ floorplan τ L.p ∧
    Hinge D.Λ τ.P L.s.i (q.bridge j) v ∧ IsRound (L.s.i v.x) (v.E.col 0) 0.0001

section
variable {D : Reel} {τ : Tune} {L : Leaf} {q : Program} {w : ℝ} {Y : Set (V 4)}

lemma Lawn.board {i : Mirror.Brief} (h : Lawn D τ L q w Y)
    (c : τ.c = i.c) (per : L.s.P = τ.P) (l : D.Λ = i.θ.Λ)
    {X : Set (V 4)} (s : X ⊆ floorplan τ L.p) :
    Mirror.Board i τ.b w X Y L.s q where
  subset := s.trans h.subset
  periodic := by rw [per]; exact h.periodic
  separated := h.separated
  tube := h.tube
  spare := c ▸ h.spare
  hinges j hj := by
    obtain ⟨v, ⟨hv, hn⟩, a, r⟩ := h.hinges j (by rwa [c])
    exact ⟨v, ⟨hv, fun e => hn (s e)⟩, by rwa [per, ← l], r⟩

end

namespace Recital

/-- We add sites on the time slots of cycles. It doesn't hurt to use a
slot on *every* step of the cycles, whether an echo of a hinge site or not;
this makes echo bookkeeping especially simple. -/
def plan (τ : Tune) (L : Leaf) (q : Program) : Set (V 4) :=
  floorplan τ L.p ∪
    {x | ∃ j ∈ τ.c.nodes, ∃ i, x = q.bridgePoint L.s.i j (L.B.slots ⟨.cy j, i⟩ 0)}

variable {P : Palette} {D : Reel} {τ : Tune} {L : Leaf} {m : Medal} {η : ℝ}
  (h : Recital P D τ L m η)
include h

lemma gain : τ.b ^ 500 < τ.b ^ 400 :=
  pow_lt_pow_right_of_lt_one₀ h.timing.b_pos h.b (by decide)

lemma timed {x y : V 4} (d : τ.b ^ 400 ≤ |x 0 - y 0|) :
    τ.b ^ 500 < dist x y :=
  h.gain.trans_le <| d.trans <| by simpa [Real.dist_eq] using dist_le_pi_dist x y 0

lemma slot_far {t} (ht : τ.Step t) {x : V 4} {k} (ex : x 0 = L.B.slots t k) :
    ∀ y ∈ floorplan τ L.p, τ.b ^ 500 < dist x y := by
  rintro _ ⟨i, hi, rfl⟩
  exact h.timed (by rw [ex]; exact h.parking.away ht hi.corner.post k)

lemma slots_sep {t u k l} (ht : τ.Step t) (hu : τ.Step u)
    (ne : t = u → k ≠ l) {x y : V 4} (ex : x 0 = L.B.slots t k) (ey : y 0 = L.B.slots u l) :
    τ.b ^ 500 < dist x y := by
  apply h.timed; rw [ex, ey]
  exact le_of_not_gt fun lt => (h.parking.sep ht hu lt).elim ne

lemma sep (q : Program) :
    (plan τ L q).Pairwise (fun y z => τ.b ^ 500 < dist y z) := by
  rintro y (a | ⟨i, hi, k, rfl⟩) z (b | ⟨j, hj, l, rfl⟩) ne
  · obtain ⟨i, hi, rfl⟩ := a; obtain ⟨j, hj, rfl⟩ := b
    refine h.gain.trans_le <| h.positions.sep hi.corner hj.corner.post ?_
    rw [hi.fixed, hj.fixed]
    exact fun E => ne (congrArg _ E)
  · rw [dist_comm]; exact h.slot_far (t := ⟨.cy j, l⟩) hj (tx_zero ..) _ a
  · exact h.slot_far (t := ⟨.cy i, k⟩) hi (tx_zero ..) _ b
  · refine h.slots_sep (t := ⟨.cy i, k⟩) (u := ⟨.cy j, l⟩) (k := 0) (l := 0) hi hj ?_ rfl rfl
    rintro ⟨⟩ _; exact ne rfl

lemma echo [HeaderFace] [EndAPI] :
    Function.Periodic (· ∈ plan τ L (P.music D τ L m)) (tx τ.P 0) := by
  have step (d : ℤ) : ∀ x ∈ plan τ L (P.music D τ L m),
      x + tx (d*τ.P) 0 ∈ plan τ L (P.music D τ L m) := by
    rintro x (⟨k, hk, rfl⟩ | ⟨j, hj, i, rfl⟩)
    · exact .inl ⟨τ.shift d k, (τ.spot_shift d k).mpr hk,
        congrArg Vertex.x (h.player.echo_v hk.corner.post d).symm⟩
    · refine .inr ⟨j, hj, i + d * τ.N, ?_⟩
      have closed : ClosedRay τ.P L.s.i (m.bridge j) :=
        ⟨(h.gold.atBridge j hj).choose_spec.roundTrip, h.timing.P_pos, h.period ▸ h.head.frame_red.periodic⟩
      unfold Program.bridgePoint Frame.point
      have e := h.parking.echo (t := ⟨.cy j, i⟩) hj d 0
      change L.B.slots ⟨.cy j, i + d * τ.N⟩ 0 = _ at e
      have per : Function.Periodic (ray L.s.i 0 (m.bridge j)) (d * τ.P) :=
        by simpa using (EndAPI.periodic_ray closed).zsmul d
      rw [e, h.matches_program.bridge hj, per, ← tx_add, add_zero]
  intro x
  apply propext
  constructor
  · intro hy; simpa [add_assoc, ← tx_add] using step (-1) _ hy
  · intro hx; simpa using step 1 _ hx

lemma logic_room {l} (hl : l ∈ τ.c.emitters) {w : ℝ} (hw : 0 < w) :
    let x := logicEvent (P.music D τ L m).knob l
    rad (sp x) < w ∧ ∀ y ∈ plan τ L (P.music D τ L m), τ.b ^ 500 < dist x y := by
  change rad (sp (tx (τ.gateTime D.w l) 0)) < w ∧ _
  refine ⟨by simpa using hw, ?_⟩
  obtain ⟨lg, le⟩ := τ.c.mem_emitters.mp hl
  rintro y (⟨k, hk, rfl⟩ | ⟨j, hj, i, rfl⟩)
  · let a : Arm := .into ⟨l, 0⟩
    have ha : a ∈ τ.c.arms := τ.c.mem_arms.mpr ⟨lg, fun e => by cases e⟩
    change _ < dist (tx (τ.gateTime D.w l) 0) _
    rw [← show L.p.z (τ.gate a 0) = tx (τ.gateTime D.w l) 0 from
      (h.opened ha).trans (ite_eq_left le), dist_comm]
    refine h.gain.trans_le (h.positions.sep hk.corner (h.timing.score.gate_post ha _) ?_)
    rw [hk.fixed, h.timing.score.place_gate]
    exact fun e => τ.not_corner_gate a 0 (e ▸ hk.corner)
  · rw [dist_comm]; exact h.timed (h.gate_slot (t := ⟨.cy j, i⟩) hj 0 lg)

lemma link_room {e} (he : e ∈ τ.c.links) :
    ∀ y ∈ plan τ L (P.music D τ L m),
    τ.b ^ 500 < dist ((P.music D τ L m).event (.link e)) y := by
  have ex : (P.music D τ L m).event (.link e) 0 = L.B.slots (linkBeat τ e) 0 := h.link_time 0 he
  rintro y (hy | ⟨j, hj, i, rfl⟩)
  · exact h.slot_far (h.step he) ex y hy
  · exact h.slots_sep (u := ⟨.cy j, i⟩) (l := 0) (h.step he) hj (fun e => by cases e) ex rfl

lemma bridge_room (q : Program) {j} (hj : j ∈ τ.c.nodes) :
    ∀ y ∈ plan τ L q,
      τ.b ^ 500 < dist (q.bridgePoint L.s.i j (L.B.slots ⟨.cy j, 0⟩ 1)) y := by
  have ht : τ.Step ⟨.cy j, 0⟩ := hj
  rintro y (hy | ⟨j', hj', i, rfl⟩)
  · exact h.slot_far ht (k := 1) rfl y hy
  · exact h.slots_sep (u := ⟨.cy j', i⟩) (k := 1) (l := 0) ht hj' (fun _ => by decide) rfl rfl

end Recital

open SmoothBranching.Ultra

/-- After winning all strong tests. -/
structure Concert (P : Hy Palette) (D : Reel) (τ : Hy Tune) (L : Hy Leaf)
    (m : Hy Medal) (η : Hy ℝ) : Prop extends Scene D τ L.p L.s L.B where
  gold : Ev (m.Gold τ (P.card D τ L) D.Λ η)
  tiny : η ≺ 1
  ok : Ev (P.OK D τ L.s)
  logic : Ev (∀ l ∈ τ.c.gates, l.Emits → L.B.f.x l = 0)
  near {a} : a ∈ D.c.arms → Near (𝓝 (D.seat a))
    (sp (gate D τ L.s a.gate), P.want D τ L.s a)

namespace Concert
open SmoothBranching.Extensions

variable {P : Hy Palette} {D : Reel} {τ : Hy Tune} {L : Hy Leaf}
  {m : Hy Medal} {η : Hy ℝ} (h : Concert P D τ L m η)
include h

lemma recital : Ev (Recital P D τ L m η) := by
  have a : Ev (τ.a < 1/2) := by ugrow [h.a]
  have b : Ev (τ.b < 1) := by ugrow [h.b]
  filter_upwards [h.circuit, h.sky.header, h.period, h.good, a, b, h.H_pos, h.gate_time, h.gate_order,
    h.ok, h.booth.opens, h.valid, h.logic, h.booth.parking, h.booth.positions, h.gold]
    with i c head per g a b H t o f w p l s v z
  exact ⟨by rw [c]; exact h.reel.good, head, per, g, a, b,
    fun hl => ⟨H.trans (t _ hl).1, (t _ hl).2.trans (sub_lt_self _ H)⟩,
    fun hl hl' => o _ hl _ hl', f, w, p, fun hl => l _ hl, s, v, z⟩

variable [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI]

lemma register : Register D τ L.p L.s L.B (P.music D τ L m) := by
  refine ⟨h.toScene, ?_, .of_forall (fun _ _ => rfl), ?_, ?_⟩
  · filter_upwards [h.records, h.nest, h.recital] with i r n a using a.matches_program.voices rfl a.gold r n
  · filter_upwards [h.recital] with i r a ha
    rw [r.matches_program.ray (τ.c.arm_mem_cords.mpr ha), r.asked ha]
    change sp (gate D τ L.s a.gate) = _
    simp only [gate, post]
    split
    · exact sp_tx ..
    · exact sp_tx ..
  · intro a ha
    refine ((h.near ha).map_nhds (cd_normed (n := 0)
      (show (D.seat a).2 ≠ 0 from h.reel.mom_ne ha)).continuousAt).congr ?_
    filter_upwards [h.recital, h.arm ha] with i r ha
    rw [r.matches_program.ray (τ.c.arm_mem_cords.mpr ha), r.asked ha]

lemma along_aim {k : Hy Tick} {t : Hy ℝ} {z : Hy Shot}
    (a : Ev (AlongStep τ L.p L.s z k t)) :
    ∃ r : ℝ, ‖L.p.U k .future - r • (z.atTime L.s t).2‖ ≺ 1 := by
  have st := a.mono fun d => d.hit.step
  obtain ⟨p, hp⟩ := limit (h.style_play.tip (st.mono fun d => d.leg) (.future)).U
  by_cases ne : p = 0
  · exact ⟨0, by simpa using tiny_zero.mp (ne ▸ hp)⟩
  obtain ⟨q, hq, b, hb⟩ := baseTime h.sky.base (L.p.stamp k)
  obtain ⟨⟨x, u⟩, he, -, hu⟩ := h.sky.exists_limit (h.along_in a)
  have pos : Near (𝓝 0) (z.pos L.s t) := tiny_zero.mpr (by ugrow [h.ρ, h.along_pos a])
  obtain rfl : x = 0 := he.fst.unique pos
  have un : u ≠ 0 := rad_pos_iff.mp (hu.symm ▸ one_pos)
  have hv : tx b 0 ∈ vault := by norm_num [vault]
  have ht : Time q b t := hb.bump (by ugrow [h.along_time a, h.e])
  have c := h.sky.pan hq
  have htang : Near (𝓝 (Bichar.vel (D.g (tx b 0)) p)) (L.p.tangent L.B.g k) := by
    have hx := h.booth.setting.location (st.mono fun d => d.start)
    have hx' : Near (𝓝 0) (sp (L.p.z k)) := tiny_zero.mpr (by ugrow [hx, h.ρ])
    refine ((h.monitor.pan h.sky.base hq).base.speed hb (hx'.prodMk hp) hv ne).congr ?_
    exact .of_forall (by intro; simp [speed, Drum.stamp, Drum.tangent, tx_sp])
  have ve := (also htang (h.along_vel a)).unique (c.speed ht he hv un)
  have d := (vel_eq_iff (c.regular _ hv).sliced ne un).mp ve
  have de : dir p = u := d.trans (by rw [dir, hu, inv_one, one_smul])
  exact ⟨rad p, gap_tiny hp (by simpa [← de] using (Near.const (rad p)).smul he.snd)⟩

lemma along_coords {k : Hy Tick} {t : Hy ℝ} {z : Hy Shot}
    (a : Ev (AlongStep τ L.p L.s z k t)) (y : Hy (V 3))
    (hy : Ev ((z.atTime L.s t).2 ⬝ᵥ y = 0 ∧ L.p.T k y = 0)) : Ev (y = 0) := by
  have bound := (h.style_play.tip (a.mono fun b => b.hit.step.leg) (.future)).lower y
  obtain ⟨r, d⟩ := h.along_aim a
  have eq : Ev (L.p.lin k .future y = (dotProductB (L.p.U k .future - r • (z.atTime L.s t).2) y, 0)) := by
    filter_upwards [hy] with i e
    simp [dotProductB_apply, Drum.lin, Tick.tip, e]
  suffices Ev (‖y‖ = 0) by simpa
  vgrow [bound, d, eq]

lemma link_along {e : Hy Link} (he : Ev (e ∈ τ.c.links)) :
    Ev (let q := P.music D τ L m
        let w := Cord.link e
        AlongStep τ L.p L.s (wire q w) (linkBeat τ e) (q.time w)) := by
  filter_upwards [h.recital, he, h.register.voices] with i r he v
  dsimp only
  refine ⟨v.path_hit (r.step he), ?_⟩
  rw [r.matches_program.time (τ.c.link_mem_cords.mpr he)]
  exact Ioo_subset_Icc_self (r.slot_inside (r.step he) 0)

lemma keeps : Ev (Recital.Keeps τ L m) := by
  simp only [Recital.Keeps, ev_forall, ev_imp]
  intro e he y hy
  apply h.along_coords (h.link_along he) y
  filter_upwards [h.recital, he, hy] with i r he hy
  have d := congrFun hy 0
  have dy := congrArg sp hy
  simp only [tx_zero, sp_tx, sp_zero, Pi.zero_apply] at d dy
  refine ⟨?_, dy⟩
  simp [Shot.atTime, wire, pRay_self, r.matches_program.ray (τ.c.link_mem_cords.mpr he),
    normed_normed]
  simp [normed, smul_dotProduct, d]

lemma isMarked [ReadingAPI] [MarkAPI] [Skill] [SkillAPI] [CellAPI] :
    Ev (IsMarked (job D τ) L.s.i (P.music D τ L m)) :=
  (h.recital.and h.keeps).mono fun p => p.1.isMarked p.2

lemma space {w : ℝ} (hw : 0 < w) {x : Hy (V 3)} (p : ‖x‖ ≲ τ.ρ) : Ev (rad x < w) :=
  (near_rad (x := x) (tiny_zero.mpr (by ugrow [p, h.ρ]))).ev (eventually_lt_nhds (rad_zero.trans_lt hw))

lemma link_space {w : ℝ} (hw : 0 < w) {e : Hy Link} (he : Ev (e ∈ τ.c.links)) :
    Ev (rad (sp ((P.music D τ L m).event (.link e))) < w) := by
  simpa [wire, Shot.pos, Shot.atTime, pRay_fst, Program.event] using h.space hw (h.along_pos (h.link_along he))

lemma bridge_along {j : Hy Node} (hj : Ev (j ∈ τ.c.nodes)) (i : Hy ℤ) (k : Fin 8) :
    Ev (AlongStep τ L.p L.s (center (P.music D τ L m) j)
      ⟨.cy j, i⟩ (L.B.slots ⟨.cy j, i⟩ k)) := by
  filter_upwards [hj, h.recital, h.register.voices] with b hj r v
  exact ⟨v.cycle_hit hj _, Ioo_subset_Icc_self (r.slot_inside (t := ⟨.cy j, i⟩) hj _)⟩

lemma bridge_pos {j : Hy Node} (hj : Ev (j ∈ τ.c.nodes)) (i : Hy ℤ) (k : Fin 8) :
    ‖sp ((P.music D τ L m).bridgePoint L.s.i j (L.B.slots ⟨.cy j, i⟩ k))‖ ≲ τ.ρ := by
  simpa [Program.bridgePoint, Frame.point, Shot.pos, Shot.atTime, center, pRay_fst] using
    h.along_pos (h.bridge_along hj i k)

open Recital

lemma hinge (hr : IsRound (D.g 0) (upright D.g 0) 0.0001)
    {j : Hy Node} (hj : Ev (j ∈ τ.c.nodes)) :
    Ev (let q := P.music D τ L m
        ∃ v : Vertex, v.x ∈ Recital.plan τ L q \ floorplan τ L.p ∧
          Hinge D.Λ τ.P L.s.i (q.bridge j) v ∧ IsRound (L.s.i v.x) (v.E.col 0) 0.0001) := by
  let q : Hy Program := P.music D τ L m
  let k : Hy Tick := ⟨.cy j, 0⟩
  let t : Hy ℝ := L.B.slots k 0
  have st : Ev (τ.Step k) := hj
  have s : Ev (L.p.stamp k = 0) := (hj.and h.valid).mono fun p => p.2.zero p.1
  have f : Ev (∃ v : Vertex, Hinge D.Λ τ.P L.s.i (q.bridge j) v ∧
      v.x = q.bridgePoint L.s.i j t ∧ ‖v.E - (L.p.v k).E‖ ≤ η) := by
    filter_upwards [hj, h.recital, st] with i hj r st
    have mid := r.parking.mid st 0
    obtain ⟨v, hv, ex, de⟩ := r.gold.hinge j hj 0 ⟨le_rfl, r.timing.score.N_pos⟩ _ mid
    change v.x 0 = t at ex
    refine ⟨v, ?_, ?_, de⟩
    · dsimp only [q]; rw [r.matches_program.bridge hj]; exact hv
    · unfold Program.bridgePoint Frame.point
      dsimp only [q]
      rw [r.matches_program.bridge hj, ← ex]
      exact (hv.aligned.pos ▸ (tx_sp _).symm)
  obtain ⟨v, hv⟩ := ev_exists.mp f
  have corner := st.mono fun x => x.start
  have src : Time 0 0 (L.p.stamp k) := by
    simpa [Time] using ((Near.const (0 : ℝ)).congr (s.mono fun e => e.symm))
  have dst : Time 0 0 t := src.bump (by ugrow [h.along_time (h.bridge_along hj 0 0), h.e])
  have sx := h.booth.setting.location corner
  have dx := h.bridge_pos hj 0 0
  have base := BaseTime.zero D
  have cen : tx 0 0 ∈ vault := by norm_num [vault]
  have sg : Near (𝓝 (D.g 0)) (L.B.g (L.p.z k)) := by
    simpa [Drum.stamp] using (h.monitor.pan h.sky.base base).base.met src
      (x := sp (L.p.z k)) (tiny_zero.mpr (by ugrow [sx, h.ρ])) cen
  have dg : Near (𝓝 (D.g 0)) (L.s.i v.x) := by
    let x : Hy (V 3) := sp (q.bridgePoint L.s.i j t)
    have g := (h.sky.pan base).met dst (x := x) (tiny_zero.mpr (by ugrow [dx, h.ρ])) cen
    rw [tx_zero_zero] at g
    refine g.congr ?_
    filter_upwards [hv] with i hv
    rw [hv.2.1]
    simp [x, Program.bridgePoint, Frame.point]
  have up : Near (𝓝 (upright D.g 0)) ((L.p.v k).E.col 0) := by
    refine also ?_ (h.booth.setting.vertical corner)
    unfold upright
    exact near_tx (((sg.tendsto.matrix_elem 0 0).neg.sqrt).inv₀
      (Real.sqrt_pos.mpr (neg_pos.mpr hr.vertical)).ne') (.const _)
  have col : Near (𝓝 (upright D.g 0)) (v.E.col 0) := by
    refine also up (tiny_zero.mp ?_)
    have d : Near (𝓝 0) (v.E - (L.p.v k).E) :=
      tiny_zero.mpr (by ugrow [hv.mono (fun p => p.2.2), h.tiny])
    exact tendsto_pi_nhds.mpr fun i => d.tendsto.matrix_elem i _
  filter_upwards [hv, h.recital, hj, st, (dg.prodMk col).ev hr.eventually] with i hv r hj st rd
  refine ⟨v, ⟨.inr ⟨j, hj, 0, hv.2.1⟩, fun old => ?_⟩, hv.1, rd ?_⟩
  · have d := r.slot_far st (x := v.x) (k := 0) (by rw [hv.2.1]; rfl) _ old
    exact (pow_pos r.timing.b_pos 500).not_ge (by simpa using d.le)
  · exact hv.1.aligned.seat.sliced.isSymm

lemma lawn [EndAPI] {w : ℝ} (hw : 0 < w) (hr : IsRound (D.g 0) (upright D.g 0) 0.0001) :
    Ev (∃ Y, Lawn D τ L (P.music D τ L m) w Y) := by
  let q : Hy Program := P.music D τ L m
  have hv : Ev (∀ j ∈ τ.c.nodes, ∃ v : Vertex,
      v.x ∈ Recital.plan τ L q \ floorplan τ L.p ∧
      Hinge D.Λ τ.P L.s.i (q.bridge j) v ∧ IsRound (L.s.i v.x) (v.E.col 0) 0.0001) :=
    ev_forall.mpr fun _ => ev_imp.mpr (h.hinge hr)
  have links : Ev (∀ e ∈ τ.c.links, rad (sp (q.event (.link e))) < w) :=
    ev_forall.mpr fun _ => ev_imp.mpr (h.link_space hw)
  have floor : Ev (∀ k, τ.Spot k → rad (sp (L.p.z k)) < w) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hk =>
      h.space hw (h.booth.setting.location (hk.mono fun d => d.corner))
  have band (k) : Ev (∀ j ∈ τ.c.nodes, ∀ i,
      rad (sp (q.bridgePoint L.s.i j (L.B.slots ⟨.cy j, i⟩ k))) < w) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hj => ev_forall.mpr fun i => h.space hw (h.bridge_pos hj i k)
  filter_upwards [hv, h.recital, links, floor, band 0, band 1] with i hv r l f b c
  refine ⟨Recital.plan τ L q, subset_union_left, r.echo, ?_, r.sep _, ⟨?_, ?_, ?_⟩, hv⟩
  · rintro y (⟨k, hk, rfl⟩ | ⟨j, hj, n, rfl⟩)
    · exact f k hk
    · exact b j hj n
  · exact fun _ hl => r.logic_room hl hw
  · exact fun e he => ⟨l e he, r.link_room he⟩
  · exact fun j hj => ⟨_, c j hj 0, r.bridge_room _ hj⟩

end Concert

/-! ## Before winning

The gate residuals for the scorecard are the placement and angle tests. We
explain here why, provided a sufficiently sharp estimate of movement of
the desired position and momentum, they're sufficient for playing.
-/

/-- One response to the strong placement request, with angle and position
errors negligible compared with the turns and placements. -/
structure Soundcheck (P : Hy Palette) (D : Reel) (τ : Hy Tune) (L : Hy Leaf) : Prop
    extends Scene D τ L.p L.s L.B where
  deck : Deck D τ P.A
  desk : Ev (L.B.f = P.A.desk D τ L.d)
  ok : Ev (P.OK D τ L.s)
  aim {a} : a ∈ D.c.arms → ‖P.want D τ L.s a - P.A.mom D a‖ ≺ δ τ
  station {l} : l ∈ D.c.gates → ‖sp (gate D τ L.s l) - D.x l‖ ≺ δ τ

namespace Soundcheck

variable {P : Hy Palette} {D : Reel} {τ : Hy Tune} {L : Hy Leaf} (h : Soundcheck P D τ L)
include h

lemma concert {m : Hy Medal} {η : Hy ℝ}
    (g : Ev (m.Gold τ (P.card D τ L) D.Λ η)) (e : η ≺ 1) : Concert P D τ L m η where
  toScene := h.toScene
  gold := g
  tiny := e
  ok := h.ok
  logic := h.desk.mono fun d l _ he => by rw [d]; exact Frames.desk_logic _ _ _ _ _ he
  near ha := (tiny.mpr (by ugrow [h.station (D.c.mem_arms.mp ha).1, h.δ₁])).prodMk
    (also (h.deck.mom ha) (by ugrow [h.aim ha, h.δ₁]))

lemma cut {a} (ha : a ∈ D.c.arms) :
    Ev (GateCut (P.A.k D a)
      (tilt (P.A.k D a) (P.A.mom D a) (δ τ) (turnKey a L.d))
      ((P.card D τ L).gateCut τ a) (sp (L.p.z (τ.gate a 0))) τ.r τ.L) := by
  filter_upwards [h.valid, h.score, h.arm ha, h.booth.opens, h.desk] with i p s ha o d
  have leg := s.armLeg_leg ha 0
  refine ⟨(p.charts leg _).here _, fun y => Prod.ext ?_ ?_⟩
  · have g := p.gate (h := a.gateSide) leg
      (by rw [Score.armLeg_tip]; exact τ.not_corner_gate a 0) y
    rw [Player.coord, Score.armLeg_tip, o.U ha, d] at g
    exact g
  · have t := p.coord_T leg a.gateSide y
    rw [Player.coord, Score.armLeg_tip, o.T ha, d] at t
    exact t

variable [HeaderFace]

lemma angle {a} (ha : a ∈ D.c.arms) :
    (P.card D τ L).budgeted τ a - 1 ≺ δ τ ∧
    ‖(τ.L / δ τ) • ((P.card D τ L).aim τ a).2 - turnKey a L.d‖ ≺ 1 :=
  ((h.deck.commands ha).angle_limit _ (by ugrow [h.δ₁]) (h.aim ha) h.r_pos h.L_pos (h.cut ha)).2

omit [SiteCore] [HeaderFace] h in
private lemma out {n} {x y : Hy (V n)} {k : Hy ℝ} (hk : Ev (0 < k)) (d : ‖k • y - x‖ ≺ 1) :
    Ev (∀ j, Out (x j) (y j)) := by
  have e : Ev (‖k • y - x‖ ≤ 1) := by ugrow [d]
  filter_upwards [hk, e] with i p e j hj
  apply nonneg_of_mul_nonneg_right _ p
  rw [mul_left_comm]
  exact out_of_close ((norm_le_pi_norm (k • y - x) j).trans e) hj

lemma turns {a} (ha : a ∈ D.c.arms) :
    Ev (∀ θ : V 2, ‖θ‖ ≤ τ.b ^ 500000 → ∀ j, Out (turnKey a L.d j) ((((P.card D τ L).aim τ a).2 - θ) j)) := by
  refine ev_forall.mpr fun θ => ev_imp.mpr fun e => out (k := τ.L / δ τ) (by ugrow [h.L_pos, h.δ_pos]) ?_
  simp only [smul_sub, sub_right_comm _ (_ • _) (turnKey _ _)]
  have small : ‖(τ.L / δ τ) • θ‖ ≺ 1 := by unfold δ; vgrow [e, h.Lu, h.b₁]
  vgrow [(h.angle ha).2, small]

lemma marks {l} (hl : l ∈ D.c.gates) :
    Ev (∀ j, Out (placeKey l L.d j) ((P.card D τ L).target l j)) := by
  by_cases m : l.Emits
  · simp only [card, ite_eq_left m]
    exact .of_forall fun _ => out_self _
  refine out (k := (δ τ)⁻¹) (by ugrow [h.δ_pos]) ?_
  have eq : Ev ((δ τ)⁻¹ • (P.card D τ L).target l - placeKey l L.d =
      -((δ τ)⁻¹ • (sp (gate D τ L.s l) - D.x l))) := by
    filter_upwards [h.desk, h.δ_pos] with i d p
    simp only [card, d, m, ite_false, gate, redEvent, sp_tx, Frames.desk,
      smul_sub, smul_add, inv_smul_smul₀ p.ne']
    abel
  vgrow [eq, h.station hl]

lemma budget {a} (ha : a ∈ D.c.arms) :
    Ev ((P.card D τ L).budgeted τ a ∈ Icc D.M⁻¹ D.M) := by
  have dm : 1 < D.M := (by norm_num : (1:ℝ)<2).trans_le h.reel.bound
  exact (tiny_real.mpr (by ugrow [(h.angle ha).1, h.δ₁])).mem (Icc_mem_nhds (inv_lt_one_of_one_lt₀ dm) dm)

lemma ready : Ev ((P.card D τ L).Ready τ D.M (fun e => (linkBeat τ e).i) L.d) := by
  have marks : Ev (∀ l ∈ τ.c.gates, ∀ j, Out (placeKey l L.d j) ((P.card D τ L).target l j)) :=
    h.gates (fun _ => h.marks)
  have budget : Ev (∀ a ∈ τ.c.arms, (P.card D τ L).budgeted τ a ∈ Icc D.M⁻¹ D.M) :=
    h.arms (fun _ => h.budget)
  have turns : Ev (∀ a ∈ τ.c.arms, ∀ θ : V 2, ‖θ‖ ≤ τ.b ^ 500000 →
      ∀ j, Out (turnKey a L.d j) ((((P.card D τ L).aim τ a).2 - θ) j)) :=
    h.arms (fun _ => h.turns)
  filter_upwards [h.valid, marks, budget, turns, h.score, h.booth.parking] with i p m b t s park
  exact ⟨p, m, b, t, fun _ he => ⟨linkStep s he, park.mid (linkStep s he) 0⟩⟩

end Soundcheck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates
