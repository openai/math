module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDAGPrivacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRoundProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Thread
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Cast
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Weak

/-!
# Laying out weak vertices

See Ni, Nn. We need not reserve secondary sites when building the strong
placement. We start here at the strong system with room in an open set
for one hinge per bridge. We can slide each hinge a little; this allows
privacy (avoiding intersections of marked rays). We can put all needed
paired insertion sites in the same open set, using the tails of marked
rays, again with privacy.

We thus get:

* hinge flights free except for that hinge, also in the limit when
  other sites undergo small moves;
* on a launch along an operated socket, exactly the two paired sites;
* on stable link halves, no sites;
* on logic inputs between event and horizon crossing, no sites.

This concerns non-tiny vertices only.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Weak
open SmoothBranching.Hb hiding Phase
open SmoothBranching.Bichar SmoothBranching.Code SmoothBranching.Geometry Mirror Cal Filter Set
open scoped Matrix.Norms.Elementwise Topology

/-- Operate on all arms and just the unstable link sockets. -/
def target : Cord → Socket
  | .arm e => .arm e
  | .link e => .link e .unstable

lemma target_cord (w) : (target w).cord = w := by cases w <;> rfl

lemma target_mem {c : Circuit} {w} (hw : w ∈ c.cords) : target w ∈ c.sockets :=
  c.mem_sockets.mpr (by rwa [target_cord])

/-- Direction from bridge to endpoint. -/
def flightHalf : End → Half
  | .stable => .past
  | .unstable => .future

lemma flight_before (s : End) {t u} :
    (flightHalf s).sign * t < (flightHalf s).sign * u ↔ signed s u < signed s t := by
  cases s <;> simp [flightHalf,Half.sign,signed]

structure Origin (m : Brief) where
  s : Site
  k : MarkKit
  z : Knob → ℝ
  stage : Set (V 4)
  wing : Set (V 4)

variable {m : Brief}

namespace Origin

variable (o : Origin m)

abbrev j := m.job .base o.s.p

def u : BG o.k o.j := ⟨o.s.i,o.z⟩

def cross := o.s.program.crossTime o.s.i o.s.shell.sheet

def Private (t : ℝ) := o.s.program.Private m.c o.j.P o.u.g t

def bridge (n : Node) (t : ℝ) := Bichar.event o.u.g 0 (o.u.bridge n) t

def path (x : Socket) (t : ℝ) := Bichar.event o.u.g (o.u.time x) (o.u.state x 0) t

def times (x : Socket) : Set ℝ :=
  {t | signed x.side (o.u.time x) < signed x.side t ∧ o.path x t ∈ o.wing ∧ o.Private t}

structure Joint (n : Node) (v : Vertex) : Prop where
  hinge : Hinge m.θ.Λ o.j.P o.u.g (o.u.bridge n) v
  round : IsRound (o.u.g v.x) (v.E.col 0) 0.0001
  wing : v.x ∈ o.wing
  privacy : o.Private (v.x 0)

structure Good : Prop where
  geo : MarkedGeo m.c o.j.P Sector.R o.u.g o.s.shell.sheet o.s.shell.src o.s.shell.sink o.s.program
  band : IBand o.s.shell.sheet
  sound : o.u.Sound Weak.tube
  mount : o.u.Mounted Weak.tube o.s.program
  spare : Spare m.c o.u.g o.s.program o.stage
  hinges : Hinges m o.s.shell o.s.program o.wing
  op : IsOpen o.wing
  periodic : Function.Periodic (· ∈ o.wing) (tx o.j.P 0)

lemma Joint.pos {o : Origin m} {n v} (h : o.Joint n v) :
    o.bridge n (v.x 0) = v.x := by
  rw [bridge,Bichar.event, ← h.hinge.aligned.pos,tx_sp]

namespace Good
open SmoothBranching.Extensions

variable {o : Origin m} {n : Node} {x : Socket} (h : o.Good)
include h

lemma job : o.j.Good := h.sound.job

lemma clean : Clean o.j.P o.j.loss o.u.g := Thread.bg_clean h.sound

lemma pos : 0 < o.j.P := h.geo.dag.pos

lemma closed (hn : n ∈ m.c.nodes) : ClosedRay o.j.P o.u.g (o.u.bridge n) :=
  h.mount.bridge hn ▸ h.geo.dag.closedRay hn

lemma bridge_pos (hn : n ∈ m.c.nodes) (t) :
    o.bridge n t = tx t (pRay o.u.g 0 (o.s.program.bridge n) t).1 := by
  rw [bridge,h.mount.bridge hn]; rfl

lemma gap {x t} (hg : o.s.shell.sheet.gap (tx t x) ≤ 0) : tx t x ∈ Weak.tube := by
  rw [Sheet.gap,RadGraph.gap_tx] at hg
  rw [Weak.tube,mem_ofPred_eq,sp_tx]
  exact ((sub_nonpos.mp hg).trans_lt (h.band _ _).2).trans (by norm_num)

lemma bridge_leg [EndAPI] (hn : n ∈ m.c.nodes) (t) :
    Through o.u.g Weak.tube 0 (o.u.bridge n) t :=
  ⟨(h.closed hn).complete _, fun a _ =>
    show o.bridge n a ∈ Weak.tube from h.bridge_pos hn a ▸ h.gap (h.geo.dag.inside _ hn a).le⟩

lemma privacy [EndAPI] [DAGAPI] : Dense {t | o.Private t} :=
  h.geo.dense_private

lemma joint [EndAPI] [DAGAPI] [SlideAPI] (hn : n ∈ m.c.nodes) : ∃ v, o.Joint n v := by
  obtain ⟨v,hv,hg,r⟩ := h.hinges n hn
  have hh : Hinge m.θ.Λ o.j.P o.u.g (o.u.bridge n) v := h.mount.bridge hn ▸ hg
  have reg := h.clean.of_le (show 4 ≤ o.j.loss by have := o.j.loss_bound; omega)
  have reg' : ∀ z ∈ Weak.tube, ContDiffAt ℝ 4 o.u.g z := by simpa using reg.cd
  obtain ⟨w,tw,w₀,ew⟩ := hh.slide reg.per ((h.bridge_leg hn _).mono reg') (h.closed hn).fixed
  have here : v.x ∈ Weak.tube := by
    simpa only [← hh.aligned.pos,tx_sp] using (h.bridge_leg hn (v.x 0)).finish
  have tw : Tendsto w (𝓝 (v.x 0)) (𝓝 v) := by nth_rw 2 [← w₀]; exact tw
  have wx := Vertex.continuous_x.continuousAt.tendsto.comp tw
  have we := (Vertex.continuous_E.continuousAt.tendsto.comp tw).matrix_col 0
  have rd := (((reg.cd _ here).continuousAt.tendsto.comp wx).prodMk_nhds we).eventually
    r.eventually
  obtain ⟨τ,hτ,⟨he,hg⟩,hw,hr⟩ :=
    ((mem_closure_iff_frequently.mp (h.privacy _)).and_eventually
      (ew.and ((wx.eventually (h.op.eventually_mem hv)).and rd))).exists
  exact ⟨_,hg,hr hg.aligned.seat.sliced.isSymm,hw,he.symm ▸ hτ⟩

variable [MarkAPI]

lemma path_pos (hx : x ∈ m.c.sockets) (t) :
    o.path x t = tx t (o.s.program.along o.u.g x.cord t).1 := by
  rw [Program.along, ← h.mount.ray h.job hx, ← h.mount.time hx,pRay_normed]
  rfl

lemma follows (hx : x ∈ m.c.sockets) (t) :
    o.s.program.followsTo o.u.g x.cord t ↔ Lives o.u.g (o.u.time x) (o.u.state x 0) t := by
  rw [Program.followsTo, ← h.mount.ray h.job hx, ← h.mount.time hx,lives_normed]

lemma peeled [EndAPI] (hx : x ∈ m.c.sockets) :
    Peeled o.u.g x.side (o.u.bridge (x.bridge m.c)) (o.u.time x) (o.u.state x 0) := by
  rw [← peeled_normed,h.mount.ray h.job hx,h.mount.time hx,
    h.mount.bridge (h.geo.valid.socket_bridge hx)]
  exact h.geo.marks.socket x hx

variable [DAGAPI]

lemma covered (hx : x ∈ m.c.sockets) :
    Covered x.side o.u.g (o.u.time x) (o.u.state x 0) := by
  have hs := h.geo.socket hx
  intro t ht
  rw [h.mount.time hx] at ht
  rw [← through_normed,h.mount.time hx,h.mount.ray h.job hx]
  refine ⟨(hs.through ht).lives, fun a ha => h.gap (hs.gap ?_)⟩
  generalize x.side = s at ht ⊢
  cases s with
  | stable =>
    rw [signed,signed] at ht ⊢
    rw [uIcc_of_le ht] at ha
    exact ha.1
  | unstable =>
    rw [signed,signed,neg_le_neg_iff] at ht ⊢
    rw [uIcc_of_ge ht] at ha
    exact ha.2

lemma times_lives (hx : x ∈ m.c.sockets) {t} (ht : t ∈ o.times x) :
    Lives o.u.g (o.u.time x) (o.u.state x 0) t :=
  (h.covered hx ht.1.le).lives

lemma times_room [EndAPI] (hx : x ∈ m.c.sockets)
    {v} (hv : o.Joint (x.bridge m.c) v) :
    (interior (closure (o.times x))).Nonempty := by
  let a := v.x 0
  let t := o.u.time x
  let e := o.u.state x 0
  let p := pRay o.u.g t e
  have tn := (((h.closed (h.geo.valid.socket_bridge hx)).endsAt_sample a).mp
    (h.peeled hx).toEndsAt).2.fst_nhds
  have tn : Tendsto (fun k : ℤ => tx a (p (a + k * o.j.P)).1) x.side.towards (𝓝 v.x) :=
    hv.pos ▸ tendsto_tx₄ tendsto_const_nhds tn
  obtain ⟨k,hk,hfar⟩ := ((tn.eventually (h.op.eventually_mem hv.wing)).and
    (beyond h.pos x.side (t - a))).exists
  let u := a + k * o.j.P
  let good (u : ℝ) := signed x.side t < signed x.side u ∧ o.path x u ∈ o.wing
  have hu : good u := by
    constructor
    · unfold u
      generalize x.side = s at hfar ⊢
      cases s <;> simp only [signed] at hfar ⊢ <;> linarith
    · have sh := h.periodic.zsmul k (tx a (p u).1)
      rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul,smul_zero, ← tx_add, add_zero] at sh
      exact sh.mpr hk
  have op {u} (hu : good u) : ∀ᶠ y in 𝓝 u, good y :=
    let tp : ContinuousAt (o.path x) u :=
      tendsto_tx₄ tendsto_id (h.covered hx hu.1.le).lives.deriv.continuousAt.tendsto.fst_nhds
    ((continuous_signed x.side).continuousAt.eventually
      (eventually_gt_nhds hu.1)).and (tp.eventually (h.op.eventually_mem hu.2))
  refine ⟨u,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [op hu] with y hy
  exact mem_closure_iff_frequently.mpr
    (((mem_closure_iff_frequently.mp (h.privacy y)).and_eventually (op hy)).mono
      fun _ hy => ⟨hy.2.1,hy.2.2,hy.1⟩)

lemma bay [EndAPI] (hx : x ∈ m.c.sockets)
    {v} (hv : o.Joint (x.bridge m.c) v) :
    High.Bay o.u.g (o.u.time x) (o.u.state x 0) (o.times x) (flightHalf x.side) :=
  ⟨h.times_room hx hv, fun _ ht => (flight_before _).mpr ht.1,
    fun _ ht => h.times_lives hx ht⟩

-- Logic inputs

variable {i : Terminal} (hi : i ∈ m.c.terms)
include hi
local notation "inp" => Socket.arm (Arm.into i)

omit h [DAGAPI] [MarkAPI] in
lemma input_mem : inp ∈ m.c.sockets := by simpa

lemma cross_le : o.u.time inp ≤ o.cross i :=
  h.mount.time (input_mem hi) ▸ (h.geo.behavior hi).le

lemma cross_leg : Through o.u.g Weak.tube (o.u.time inp) (o.u.state inp 0) (o.cross i) := by
  have hi' := input_mem hi
  have b := h.geo.behavior hi
  rw [← through_normed,h.mount.time hi',h.mount.ray h.job hi']
  refine ⟨b.crossing.lives, fun t ht => h.gap ?_⟩
  erw [uIcc_of_le b.le] at ht
  rcases ht.2.lt_or_eq with h|rfl
  · exact (b.gap_before h).le
  · exact b.crossing.gap.le

omit hi in
lemma seed [CellAPI] : High.Seed o.j o.u.sample o.cross :=
  ⟨h.job,h.sound.regular,h.mount.calib.rows,fun _ hx => h.sound.cd_U hx, fun i hi _ => by
    dsimp only
    rw [← Thread.time_zero, ← Thread.state_zero]
    exact (h.cross_leg hi).lives⟩

omit hi
variable {a : Gate}

omit [DAGAPI] in
lemma logic (ha : a ∈ m.c.emitters) :
    o.u.sample.gate a = logicEvent o.s.program.knob a := by
  have c := h.mount.repr.compatible
  rw [h.sound.regular.logic _ ha,logicEvent,logicEvent]
  exact congr (congrArg tx
    (c (.gateTime a) (o.j.mem_keys.mpr (.inr (m.c.mem_emitters.mp ha).1)) (by simp [Knob.isOffset])))
    (funext fun i => c (.gatePos a i) (o.j.mem_keys.mpr (.inr ha)) (by simp [Knob.isOffset]))

omit [DAGAPI] in
lemma stage (ha : a ∈ m.c.emitters) : o.u.sample.gate a ∈ o.stage :=
  h.logic ha ▸ h.spare.logic a ha

omit h [MarkAPI] [DAGAPI] in
lemma arm_exists (ha : a ∈ m.c.gates) : ∃ b : Arm, Cord.arm b ∈ m.c.cords ∧ b.gate = a :=
  ⟨.into ⟨a,0⟩,m.c.arm_mem_cords.mpr
    (m.c.into_mem_arms.mpr (m.c.mem_terms.mpr ha)), rfl⟩

omit [DAGAPI] in
lemma gate_time (ha : a ∈ m.c.gates) :
    o.u.sample.gate a 0 = o.s.program.gateTime a := by
  obtain ⟨b,hb,rfl⟩ := arm_exists ha
  exact congrArg (fun z => z 0) (h.mount.event hb)

lemma gate (ha : a ∈ m.c.gates) : o.u.sample.gate a ∈ Weak.tube := by
  obtain ⟨b,hb,rfl⟩ := arm_exists ha
  have hp := (h.covered (x := .arm b) (m.c.mem_sockets.mpr hb) le_rfl).start
  rw [BG.tx_state,BG.point_zero] at hp
  exact hp

lemma seat (ha : a ∈ m.c.gates) : Seat o.u.g (High.lamp o.u.sample a) := by
  have t := h.sound.regular.tetrad a ha
  refine ⟨t.scale, ?_, mul_pos (inv_pos.mpr t.scale) t.time,
    (h.clean.reg _ (h.gate ha)).sliced⟩
  change pull (o.u.sample.g _) (_ • _) = _
  erw [pull_smul,t.pull,smul_smul, ← mul_pow, inv_mul_cancel₀ t.scale.ne',one_pow,one_smul]

lemma distinct {b} (ha : a ∈ m.c.gates) (hb : b ∈ m.c.emitters)
    {k : ℤ} (eq : o.u.sample.gate a + tx (k * o.j.P) 0 = o.u.sample.gate b) :
    a = b := by
  let i : Terminal := ⟨a,0⟩
  have hi : i ∈ m.c.terms := m.c.mem_terms.mpr ha
  have ha : inCord i ∈ m.c.cords :=
    m.c.arm_mem_cords.mpr (m.c.into_mem_arms.mpr hi)
  have hb' : outCord b ∈ m.c.cords :=
    m.c.arm_mem_cords.mpr (m.c.away_mem_arms.mpr hb)
  change o.u.sample.event (inCord i) + _ = o.u.sample.event (outCord b) at eq
  rw [h.mount.event ha,h.mount.event hb'] at eq
  have tm : o.s.program.time (inCord i) + k * o.j.P = o.s.program.time (outCord b) :=
    congrArg (fun z => z 0) eq
  refine (h.geo.isolated_gate i hi b hb k _ (h.geo.cord ha).lives ?_ ?_).1
  · rw [tm]; exact (h.geo.cord hb').lives
  · rw [tm,(h.geo.cord ha).self,(h.geo.cord hb').self]
    simpa only [Program.event,sp_add,sp_tx,add_zero] using congrArg sp eq

end Good
end Origin

/-! ## Array indices -/

set_option genInjectivity true in
inductive Place
  | joint (n : Node)
  | pair (w : Cord) (i : Fin 2)
  | lamp (a : Gate)
  deriving DecidableEq, Inhabited

namespace Place

def all (m : Brief) : Finset Place :=
  m.c.nodes.image joint ∪ (m.c.cords.biUnion fun w => Finset.univ.image (pair w)) ∪
    m.c.emitters.image lamp

lemma joint_mem {n} : joint n ∈ all m ↔ n ∈ m.c.nodes := by simp [all]

lemma pair_mem {w i} : pair w i ∈ all m ↔ w ∈ m.c.cords := by fin_cases i <;> simp [all]

lemma lamp_mem {a} : lamp a ∈ all m ↔ a ∈ m.c.emitters := by simp [all]

/-- Large amplitude category. -/
def big : Place → Bool
  | .lamp _ => false
  | _ => true

def num (m : Brief) (p : Place) : ℕ :=
  if h : p ∈ all m then Fintype.equivFin (all m) ⟨p,h⟩ else 0

lemma inj : Set.InjOn (num m) (all m) := by
  intro i hi j hj eq
  rw [Finset.mem_coe] at hi hj
  rw [num,num,dite_eq_left hi,dite_eq_left hj] at eq
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext eq))

def place (m : Brief) : ℕ → Place :=
  Function.invFunOn (num m) (all m)

lemma back {p} (hp : p ∈ all m) : place m (num m p) = p := inj.leftInvOn_invFunOn hp

def slots (m : Brief) := (all m).image (num m)

def tiny (m : Brief) := (slots m).filter fun n => (place m n).big = false

lemma slot {n} : n ∈ slots m ↔ ∃ p ∈ all m, num m p = n := Finset.mem_image
lemma number {p} (hp : p ∈ all m) : num m p ∈ slots m := slot.mpr ⟨p,hp,rfl⟩
lemma is_tiny {p} (hp : p ∈ all m) : num m p ∈ tiny m ↔ p.big = false := by
  simp [tiny,back hp,number hp]
lemma is_big {p} (hp : p ∈ all m) : num m p ∈ slots m \ tiny m ↔ p.big = true := by
  simp [is_tiny hp,number hp]

end Place

def hot (m : Brief) (P : ℝ) (z : Place → V 4) : Set (V 4) :=
  {x | ∃ p ∈ Place.all m, p.big ∧ ∃ k : ℤ, x = z p + tx (k*P) 0}

/-! ## Base layout -/

structure Layout (o : Origin m) where
  joint : Node → Vertex
  pair : Cord → High.Pair
  Q : Socket → High.H o.j → V 3 → ℝ

namespace Layout

variable {o : Origin m} (d : Layout o)

def v : Place → Vertex
  | .joint n => d.joint n
  | .pair w i => (d.pair w).v i
  | .lamp a => High.lamp o.u.sample a

def pos (p) := (d.v p).x

def heat : Set (V 4) := hot m o.j.P d.pos

def Located (o : Origin m) (w : Cord) (p : High.Pair) :=
  p.Located o.u.g (o.u.time (target w)) (o.u.state (target w) 0)
    (o.times (target w)) (flightHalf (target w).side)

/-- Programs for operated pairs. -/
def Programmed (o : Origin m) (w : Cord) (p : High.Pair) (Q : High.H o.j → V 3 → ℝ) :=
  ∀ A : Fin 2 → Set (V 3), (∀ i, High.Beam (A i)) →
    ∃ T ∈ 𝓝 (0 : High.H o.j), ∃ f : Fin 2 → High.H o.j → Profile,
      (∀ i, Profile.Family (f i) T) ∧
      (∀ i, ∀ h ∈ T, (f i h).Support (A i)) ∧
      ∀ h ∈ T, p.Law o.u.g (o.u.sample.U (target w)) (o.u.sample.event (target w).cord)
        (flightHalf (target w).side) (fun i => f i h) o.j.d.J (Q h)

structure Fits : Prop where
  good : o.Good
  targetQ : High.Target o.j o.u.sample o.cross d.Q
  recipe : ∀ A : Gate → Set (V 3), (∀ a ∈ m.c.emitters, High.Beam (A a)) →
    ∃ r : High.Recipe o.j, r.Good A ∧ r.Benefit o.u.sample d.Q
  joint : ∀ n ∈ m.c.nodes, o.Joint n (d.joint n)
  pair : ∀ w ∈ m.c.cords, Located o w (d.pair w)
  program : ∀ w ∈ m.c.cords, Programmed o w (d.pair w) (d.Q (target w))

theorem plan [MarkAPI] [CellAPI] [DAGAPI] [EndAPI] [SlideAPI]
    [High.PairAPI] [High.RecipeAPI] (h : o.Good) :
    ∃ d : Layout o, d.Fits := by
  obtain ⟨Q,hQ,hr⟩ := High.recipe h.seed
  choose! v hv using fun n hn => h.joint (n := n) hn
  have pairs : ∀ w ∈ m.c.cords, ∃ p,
      Located o w p ∧ Programmed o w p (Q (target w)) := by
    intro w hw
    have hx := target_mem hw
    have hb := h.bay hx (hv _ (h.geo.valid.socket_bridge hx))
    have tm := Thread.time_zero o.u (target w)
    have sc := Thread.state_zero o.u (target w)
    rw [tm,sc] at hb
    obtain ⟨p,hl,hp⟩ := High.pair (hQ.goal _ hx) h.job.2.choose_spec.J (h.sound.cd_U hx) hb
    exact ⟨p,by rw [Located,tm,sc]; exact hl,hp⟩
  choose! p loc hp using pairs
  exact ⟨⟨v,p,Q⟩,h,hQ,hr,hv,loc,hp⟩

namespace Fits

variable {d} (h : d.Fits) {w : Cord} {n : Node}
include h

lemma loc (hw : w ∈ m.c.cords) :
    (d.pair w).Located o.u.g (o.u.time (target w)) (o.u.state (target w) 0)
      (o.times (target w)) (flightHalf (target w).side) :=
  h.pair w hw

lemma early (hw : w ∈ m.c.cords) (i) :
    signed (target w).side (o.u.time (target w)) <
      signed (target w).side ((d.pair w).time i) :=
  ((h.loc hw).mem i).1

lemma pair_pos (hw : w ∈ m.c.cords) (i) :
    o.path (target w) ((d.pair w).time i) = ((d.pair w).v i).x := by
  rw [Origin.path,Bichar.event,(h.loc hw).loc,High.Pair.time,tx_sp]

lemma privacy {p} (hp : p ∈ Place.all m) (hb : p.big) : o.Private (d.pos p 0) := by
  cases p with
  | lamp => cases hb
  | joint => exact (h.joint _ (Place.joint_mem.mp hp)).privacy
  | pair w i => exact ((h.loc (Place.pair_mem.mp hp)).mem i).2.2

variable [MarkAPI] [DAGAPI]

lemma seat {p} (hp : p ∈ Place.all m) : Seat o.u.g (d.v p) := by
  cases p with
  | joint => exact (h.joint _ (Place.joint_mem.mp hp)).hinge.aligned.seat
  | pair w i => exact (h.loc (Place.pair_mem.mp hp)).seat i
  | lamp => exact h.good.seat (m.c.mem_emitters.mp (Place.lamp_mem.mp hp)).1

omit [DAGAPI] in
lemma zone {p} (hp : p ∈ Place.all m) : d.pos p ∈ if p.big then o.wing else o.stage := by
  cases p with
  | joint => exact (h.joint _ (Place.joint_mem.mp hp)).wing
  | pair w i =>
    have hw := Place.pair_mem.mp hp
    show ((d.pair w).v i).x ∈ o.wing
    exact h.pair_pos hw i ▸ ((h.loc hw).mem i).2.1
  | lamp => exact h.good.stage (Place.lamp_mem.mp hp)

/-! ### Meetings -/

variable [EndAPI]

lemma bridge_meet (hn : n ∈ m.c.nodes)
    {t p} (hp : p ∈ Place.all m) (hb : p.big) {k : ℤ}
    (meet : o.bridge n t = d.pos p + tx (k*o.j.P) 0) :
    p = .joint n := by
  have tm : t = d.pos p 0 + k*o.j.P := congrArg (fun z => z 0) meet
  rw [h.good.bridge_pos hn,tm,
    (h.good.geo.dag.closedRay hn).periodic_pRay.int_mul] at meet
  have ax : (pRay o.u.g 0 (o.s.program.bridge n) (d.pos p 0)).1 = sp (d.pos p) := by
    simpa [sp_add] using congrArg sp meet
  have pr : o.s.program.Private m.c o.j.P o.u.g _ := h.privacy hp hb
  cases p with
  | lamp => cases hb
  | joint m' =>
    have hm := Place.joint_mem.mp hp
    have eq := (h.joint m' hm).pos
    rw [h.good.bridge_pos hm] at eq
    exact congrArg Place.joint (pr.bridge hm hn ((congrArg sp eq).trans ax.symm))
  | pair w i =>
    have hw := Place.pair_mem.mp hp
    have hx := target_mem hw
    have fl := (h.good.follows hx _).mpr (h.good.times_lives hx ((h.loc hw).mem i))
    have eq := h.pair_pos hw i
    rw [h.good.path_pos hx] at eq
    exact (pr.cord_bridge (m.c.mem_sockets.mp hx) hn fl
      ((congrArg sp eq).trans ax.symm)).elim

omit [EndAPI] in
lemma path_meet {x} (hx : x ∈ m.c.sockets) {t}
    (hl : Lives o.u.g (o.u.time x) (o.u.state x 0) t)
    {p} (hp : p ∈ Place.all m) (hb : p.big) {k : ℤ}
    (meet : o.path x t = d.pos p + tx (k*o.j.P) 0) :
    k = 0 ∧ ∃ i, p = .pair x.cord i := by
  have tm : t = d.pos p 0 + k*o.j.P := congrArg (fun z => z 0) meet
  subst t
  rw [h.good.path_pos hx] at meet
  have ax : sp (d.pos p) = (o.s.program.along o.u.g x.cord (d.pos p 0 + k*o.j.P)).1 := by
    simpa [sp_add] using congrArg sp meet.symm
  have pr : o.s.program.Private m.c o.j.P o.u.g _ := h.privacy hp hb
  have fl := (h.good.follows hx _).mpr hl
  have hc := m.c.mem_sockets.mp hx
  cases p with
  | lamp => cases hb
  | joint m' =>
    have hm := Place.joint_mem.mp hp
    have eq := (h.joint m' hm).pos
    rw [h.good.bridge_pos hm] at eq
    exact (pr.bridge_cord hm hc fl ((congrArg sp eq).trans ax)).elim
  | pair w i =>
    have hw := Place.pair_mem.mp hp
    have hx := target_mem hw
    have fw := (h.good.follows hx _).mpr (h.good.times_lives hx ((h.loc hw).mem i))
    have eq := h.pair_pos hw i
    rw [h.good.path_pos hx] at eq
    obtain ⟨he,h0⟩ := pr.cord (m.c.mem_sockets.mp hx) hc fw fl ((congrArg sp eq).trans ax)
    rw [target_cord] at he
    exact ⟨h0,i,he ▸ rfl⟩

omit [EndAPI] in
lemma path_hot {x} (hx : x ∈ m.c.sockets) {t}
    (hl : Lives o.u.g (o.u.time x) (o.u.state x 0) t)
    (hit : o.path x t ∈ d.heat) :
    ∃ i, o.path x t = ((d.pair x.cord).v i).x ∧ t = (d.pair x.cord).time i := by
  obtain ⟨p,hp,hb,k,meet⟩ := hit
  obtain ⟨rfl,i,rfl⟩ := h.path_meet hx hl hp hb meet
  rw [Int.cast_zero,zero_mul,tx_zero_zero,add_zero] at meet
  exact ⟨i,meet,congrArg (fun z => z 0) meet⟩

omit [EndAPI] in
lemma wing_hot {x} (hx : x ∈ m.c.sockets) {t}
    (ht : signed x.side (o.u.time x) ≤ signed x.side t)
    (hit : o.path x t ∈ d.heat) :
    target x.cord = x ∧ ∃ i, o.path x t = ((d.pair x.cord).v i).x := by
  obtain ⟨i,hi,rfl⟩ := h.path_hot hx (h.good.covered hx ht).lives hit
  refine ⟨?_,i,hi⟩
  cases x with
  | arm => rfl
  | link e s => cases s with
    | unstable => rfl
    | stable =>
      have ne := h.early (m.c.mem_sockets.mp hx) i
      exact ((neg_lt_neg_iff.mp ne).not_ge ht).elim

omit [EndAPI] in
lemma cross {i} (hi : i ∈ m.c.terms) :
    let x := Socket.arm (.into i)
    Through o.u.g (Weak.tube \ d.heat) (o.u.time x) (o.u.state x 0) (o.cross i) := by
  have hx := Origin.Good.input_mem hi
  have tr := h.good.cross_leg hi
  refine ⟨tr.lives,fun t ht => ⟨tr.mem t ht,fun hit => ?_⟩⟩
  obtain ⟨a,-,rfl⟩ := h.path_hot hx (tr.sub ht).lives hit
  rw [uIcc_of_le (h.good.cross_le hi)] at ht
  have ne := h.early (m.c.mem_sockets.mp hx) a
  exact (neg_lt_neg_iff.mp ne).not_ge ht.1

omit [DAGAPI] [EndAPI] in
lemma gate_private {a} (ha : a ∈ m.c.gates) {p} (hp : p ∈ Place.all m) (hb : p.big) (k : ℤ) :
    o.u.sample.gate a ≠ d.pos p + tx (k*o.j.P) 0 := by
  intro eq
  have pr : o.s.program.Private m.c o.j.P o.u.g _ := h.privacy hp hb
  obtain ⟨b,hb,rfl⟩ := Origin.Good.arm_exists ha
  have tm : o.u.sample.gate b.gate 0 = d.pos p 0 + k*o.j.P := congrArg (fun z => z 0) eq
  exact pr.time hb k (tm.symm.trans (h.good.gate_time ha))

omit [EndAPI] in
lemma gate_clear {a} (ha : a ∈ m.c.gates) :
    o.u.sample.gate a ∈ Weak.tube \ d.heat :=
  ⟨h.good.gate ha,fun ⟨_,hp,hb,k,eq⟩ => h.gate_private ha hp hb k eq⟩

lemma apart_big {p q} (hp : p ∈ Place.all m) (hq : q ∈ Place.all m) (hb : q.big)
    {k : ℤ} (eq : d.pos p = d.pos q + tx (k*o.j.P) 0) : p = q := by
  cases p with
  | lamp => exact (h.gate_private (m.c.mem_emitters.mp (Place.lamp_mem.mp hp)).1 hq hb k eq).elim
  | joint n =>
    have hn := Place.joint_mem.mp hp
    exact (h.bridge_meet hn hq hb ((h.joint _ hn).pos.trans eq)).symm
  | pair w i =>
    have hw := Place.pair_mem.mp hp
    have hx := target_mem hw
    obtain ⟨rfl,j,he⟩ := h.path_meet hx (h.good.times_lives hx ((h.loc hw).mem i))
      hq hb ((h.pair_pos hw i).trans eq)
    rw [target_cord] at he
    subst q
    rw [Int.cast_zero,zero_mul,tx_zero_zero,add_zero] at eq
    have tm : (d.pair w).time i = (d.pair w).time j := congrArg (fun z => z 0) eq
    have ne := (h.loc hw).order.ne
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ne (congrArg _ tm)).elim
    · exact (ne (congrArg _ tm.symm)).elim
    · rfl

lemma apart {p q} (hp : p ∈ Place.all m) (hq : q ∈ Place.all m)
    {k : ℤ} (eq : d.pos p = d.pos q + tx (k*o.j.P) 0) : p = q := by
  by_cases hb : q.big
  · exact h.apart_big hp hq hb eq
  by_cases hb' : p.big
  · exact (h.apart_big hq hp hb' (k := -k) (by
      rw [eq,add_assoc, ← tx_add,Int.cast_neg,neg_mul,add_neg_cancel,zero_add,
        tx_zero_zero,add_zero])).symm
  have lamp {p : Place} (hb : ¬p.big) : ∃ a, p = .lamp a := by
    cases p with
    | lamp => exact ⟨_,rfl⟩
    | _ => exact (hb rfl).elim
  obtain ⟨a,rfl⟩ := lamp hb'
  obtain ⟨b,rfl⟩ := lamp hb
  exact congrArg Place.lamp (h.good.distinct (m.c.mem_emitters.mp (Place.lamp_mem.mp hq)).1
    (Place.lamp_mem.mp hp) eq.symm).symm

end Fits

/-! ### Uniform hinge clearance -/

variable {ι : Type} {l : Filter ι}

lemma echoes {P : ℝ} (hp : 0 < P) {x y : ι → V 4} {x₀ y₀}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    ∀ᶠ i in l, ∀ k : ℤ, x i = y i + tx (k*P) 0 → x₀ = y₀ + tx (k*P) 0 := by
  have ts := ((tendsto_pi_nhds.mp hx 0).sub (tendsto_pi_nhds.mp hy 0)).div_const P
  let A : Set ℝ := Int.cast '' {k : ℤ | ↑k ≠ (x₀ 0 - y₀ 0)/P}
  have c : IsClosed A := Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have no : (x₀ 0 - y₀ 0)/P ∉ A := fun ⟨_,hn,he⟩ => hn he
  have pos : ∀ᶠ i in l, sp (x i) = sp (y i) → sp x₀ = sp y₀ := by
    by_cases he : sp x₀ = sp y₀
    · exact .of_forall fun _ _ => he
    have c := (spCLM 3).continuous
    by_contra! h
    exact he (tendsto_nhds_unique_of_frequently_eq (c.continuousAt.tendsto.comp hx)
      (c.continuousAt.tendsto.comp hy) (h.mono fun _ hi => hi.1))
  filter_upwards [ts.eventually (c.isOpen_compl.eventually_mem no),pos] with i nt pos k eq
  have ti : x i 0 = y i 0 + k * P := congrArg (fun z => z 0) eq
  have tk : ↑k = (x₀ 0 - y₀ 0) / P := by
    by_contra h
    exact nt ⟨k,h,(eq_div_iff hp.ne').mpr (by linarith)⟩
  have pp := pos (by rw [eq,sp_add,sp_tx,add_zero])
  rw [← tx_sp x₀, ← tx_sp y₀, ← tx_add,add_zero,pp,(eq_div_iff hp.ne').mp tk,add_sub_cancel]

variable [MarkAPI] [DAGAPI] [EndAPI]

lemma Fits.apart_ev {d : Layout o} (h : d.Fits)
    {z : ι → Place → V 4} (hz : ∀ p ∈ Place.all m,
      Tendsto (fun i => z i p) l (𝓝 (d.pos p))) :
    ∀ᶠ i in l, ∀ p ∈ Place.all m, ∀ q ∈ Place.all m, ∀ k : ℤ,
      z i p = z i q + tx (k*o.j.P) 0 → p = q :=
  (eventually_all_finset _).mpr fun p hp => (eventually_all_finset _).mpr fun q hq =>
    (echoes h.good.pos (hz p hp) (hz q hq)).mono fun _ he k eq => h.apart hp hq (he k eq)

omit [MarkAPI] [DAGAPI] [EndAPI] in
private lemma echo_zero {P a : ℝ} (ha : a ∈ Ioo 0 P)
    {k : ℤ} (hk : a + k * P ∈ Icc 0 P) : k = 0 := by
  have p := ha.1.trans ha.2
  have hi : (k:ℝ) < 1 := (mul_lt_mul_iff_left₀ p).mp (by linarith [ha.1,hk.2])
  have lo : -1 < (k:ℝ) := (mul_lt_mul_iff_left₀ p).mp (by linarith [ha.2,hk.1])
  norm_cast at *
  omega

variable {d} {z : ι → Place → V 4} {n : Node}

namespace Fits

variable (h : d.Fits)
    (hz : ∀ p ∈ Place.all m, Tendsto (fun i => z i p) l (𝓝 (d.pos p)))
    (hn : n ∈ m.c.nodes)
include h hz hn

lemma around {t} (ht : t ∈ Icc 0 o.j.P) :
    ∀ᶠ y in l ×ˢ 𝓝 (o.bridge n t), y.2 ∈ Weak.tube \
      (hot m o.j.P (z y.1) \ {z y.1 (.joint n)}) := by
  have ec : ∀ᶠ y in l ×ˢ 𝓝 (o.bridge n t), ∀ p ∈ Place.all m, ∀ k : ℤ,
      y.2 = z y.1 p + tx (k*o.j.P) 0 → o.bridge n t = d.pos p + tx (k*o.j.P) 0 :=
    (eventually_all_finset _).mpr fun p hp =>
      echoes h.good.pos tendsto_snd ((hz p hp).comp tendsto_fst)
  have mem : o.bridge n t ∈ Weak.tube := (h.good.bridge_leg hn t).finish
  filter_upwards [ec,tendsto_snd.eventually (tube_open.eventually_mem mem)] with y ec mem
  refine ⟨mem, ?_⟩
  rintro ⟨⟨p,hp,hb,k,eq⟩,ne⟩
  have meet := ec p hp k eq
  obtain rfl := h.bridge_meet hn hp hb meet
  have tm : t = (d.joint n).x 0 + k*o.j.P := congrArg (fun z => z 0) meet
  rw [echo_zero (k := k) (h.joint n hn).hinge.inside (tm ▸ ht),
    Int.cast_zero,zero_mul,tx_zero_zero,add_zero] at eq
  exact ne eq

variable [SectionAPI]

local notation "τ" => Vertex.x (d.joint n) 0
local notation "e" => Cut.ofChart (Vertex.cut (d.joint n)) 0

omit hz [MarkAPI] [DAGAPI] in
lemma fire (t : ℝ) :
    Through o.u.g Weak.tube τ e t ∧
      tx t (ray o.u.g τ e t).1 = o.bridge n t := by
  have al := (h.joint n hn).hinge.aligned
  have eq := al.valid.ofChart
  rw [al.center] at eq
  have pos := inv_pos.mpr al.valid.pos
  have a := h.good.bridge_leg hn τ
  have b := h.good.bridge_leg hn t
  rw [eq,through_rescale pos,ray_rescale pos,a.lives.comp b.lives]
  exact ⟨a.changeStart b,rfl⟩

lemma avoid {t} (ht : t ∈ Icc 0 o.j.P) :
    ∀ᶠ y in l ×ˢ 𝓝 e,
      Through o.u.g (Weak.tube \ (hot m o.j.P (z y.1) \ {z y.1 (.joint n)})) τ y.2 t := by
  have lite := (h.good.clean.smooth l).lite (by have := o.j.loss_bound; omega)
  refine (tendsto_fst.prodMk
    (tendsto_const_nhds.prodMk_nhds (tendsto_snd.prodMk_nhds tendsto_const_nhds))).eventually
    (lite.eventually_through_sets (h.fire hn t).1
      (W := fun i => Weak.tube \ (hot m o.j.P (z i) \ {z i (.joint n)})) ?_)
  intro u hu
  rw [event,(h.fire hn u).2]
  exact h.around hz hn (ordConnected_Icc.uIcc_subset
    (Ioo_subset_Icc_self (h.joint n hn).hinge.inside) ht hu)

theorem span :
    ∃ H ∈ 𝓝 e, ∀ᶠ i in l, z i (.joint n) = (d.joint n).x → ∀ y ∈ H,
      Span o.u.g Weak.tube (hot m o.j.P (z i)) (d.joint n).x .past o.j.P 0 y := by
  obtain ⟨_,a,H,hn',he⟩ := mem_prod_iff.mp
    ((h.avoid hz hn (right_mem_Icc.mpr h.good.pos.le)).and
      (h.avoid hz hn (left_mem_Icc.mpr h.good.pos.le)))
  refine ⟨H,hn',?_⟩
  filter_upwards [a] with i hi hz y hy
  obtain ⟨b,c⟩ := he (a := (i,y)) ⟨hi,hy⟩
  have inq := (h.joint n hn).hinge.inside
  exact ⟨by simpa [Half.sign] using inq.2, by simpa [Half.sign] using inq.1,
    by simpa [hz] using b, by simpa [hz] using c⟩

end Fits
end Layout

/-! ## Threading a layout -/

open SmoothBranching.Ultra

structure Warp where
  spring : Node → Spring
  echo : Socket → ℤ

namespace Warp

variable {o : Origin m}

def wire (b : Warp) (m : Brief) (x : Socket) : Thread :=
  ⟨b.spring (x.bridge m.c), x, b.echo x⟩

structure Fits (b : Warp) (d : Layout o) : Prop where
  layout : d.Fits
  point : ∀ x ∈ m.c.sockets, ∀ᶠ z in 𝓝 0, (b.wire m x).Point o.u z
  far : ∀ x ∈ m.c.sockets, signed x.side ((d.pair x.cord).time 0) <
    signed x.side ((b.wire m x).time o.j)

variable {b : Warp} {d : Layout o}

lemma Fits.placed (h : b.Fits d) {w} (hw : w ∈ m.c.cords) :
    (b.wire m (target w)).Placed o.u (d.pair w) (o.times (target w))
      (flightHalf (target w).side) := by
  have hx := target_mem hw
  have far := h.far _ hx
  rw [target_cord] at far
  exact ⟨(h.point _ hx).self_of_nhds,h.layout.loc hw,(flight_before _).mpr far,
    (flight_before _).mpr (h.layout.early hw 1)⟩

lemma fit [CellAPI] [EndAPI] [TailAPI] [DAGAPI] [MarkAPI] [ReadingAPI]
    (h : d.Fits) {spring : Node → Spring}
    (works : ∀ n ∈ m.c.nodes, (spring n).Works o.j.P)
    (quiet : ∀ n ∈ m.c.nodes, Thread.Quiet (spring n) o.u n)
    {ι : Type} {l : Filter ι} {F} (bg : BG.Tracks Weak.tube l F o.u)
    (eq : ∀ n ∈ m.c.nodes, ∀ᶠ i in l, Thread.Quiet (spring n) (F i) n)
    {z : Socket → ι → V 3} (tz : ∀ x ∈ m.c.sockets, Tendsto (fun i => z x i) l (𝓝 (0 : V 3))) :
    ∃ echo, Fits ⟨spring,echo⟩ d ∧
      ∀ᶠ i in l, ∀ x ∈ m.c.sockets, (wire ⟨spring,echo⟩ m x).Point (F i) (z x i) := by
  have find : ∀ x ∈ m.c.sockets, ∃ j, let r : Thread := ⟨spring (x.bridge m.c), x, j⟩
      (∀ᶠ z in 𝓝 0, r.Point o.u z) ∧ (∀ᶠ i in l, r.Point (F i) (z x i)) ∧
      signed x.side ((d.pair x.cord).time 0) < signed x.side (r.time o.j) := by
    intro x hx
    have hn := h.good.geo.valid.socket_bridge hx
    have hc := h.good.covered hx
    have a := Thread.seam (works _ hn) hx (quiet _ hn) hc (h.good.sound.const _)
      (.of_forall fun _ => quiet _ hn) tendsto_id
    have b := Thread.seam (works _ hn) hx (quiet _ hn) hc bg (eq _ hn) (tz _ hx)
    exact (a.and (b.and (beyond h.good.pos _ _))).exists
  dsimp only at find
  choose! echo point ep far using find
  exact ⟨echo,⟨h,point,far⟩,(eventually_all_finset _).mpr ep⟩

open scoped ContDiff

lemma cd_grad {x} (h : d.Fits) (hx : x ∈ m.c.sockets) (q) (n : ℕ) :
    ContDiffAt ℝ n (grad (d.Q x q)) 0 := by
  have cd : ContDiff ℝ ∞ (d.Q x q) :=
    (h.targetQ.goal x hx).cd.comp (contDiff_const.prodMk contDiff_id)
  have cd' := cd.fderiv_right (m := n)
    (by rw [← Nat.cast_one, ← Nat.cast_add, ← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  exact contDiffAt_pi.mpr fun _ => (cd'.clm_apply contDiff_const).contDiffAt

namespace Fits

variable (h : b.Fits d)
include h

lemma inward {x} (hx : x ∈ m.c.sockets) {t}
    (ht : t ∈ uIcc ((b.wire m x).time o.j) (o.u.time x)) :
    signed x.side (o.u.time x) ≤ signed x.side t := by
  have hf : signed x.side (o.u.time x) < signed x.side ((b.wire m x).time o.j) :=
    (h.point x hx).self_of_nhds.far
  generalize x.side = s at hf ⊢
  cases s with
  | stable =>
    rw [signed,signed] at hf ⊢
    rw [uIcc_of_ge hf.le] at ht
    exact ht.1
  | unstable =>
    rw [signed,signed,neg_lt_neg_iff] at hf
    rw [signed,signed,neg_le_neg_iff]
    rw [uIcc_of_le hf.le] at ht
    exact ht.2

variable [CellAPI] [MarkAPI] [DAGAPI] [ReadingAPI]
variable {ε : Hy ℝ} {f : Socket → Hy (Thread.Shot o.k o.j)}
local notation "J" => o.j.d.J

lemma graph {q} {pulse : Cord → Fin 2 → Profile} {v : Cord → Fin 2 → Hy Vertex}
    (fast : ∀ x ∈ m.c.sockets, (b.wire m x).Fast J d.heat ε o.u (f x))
    (law : ∀ w ∈ m.c.cords, (d.pair w).Law o.u.g (o.u.sample.U (target w))
      (o.u.sample.event (target w).cord) (flightHalf (target w).side) (pulse w) J
      (d.Q (target w) q))
    (kick : ∀ w ∈ m.c.cords, ∀ i, Kick J Weak.tube d.heat ε o.u.g
      (f (target w)).g (f (target w)).G ((d.pair w).v i) (v w i) (pulse w i).phi)
    (time : ∀ w ∈ m.c.cords, ∀ i, Ev ((v w i).x 0 = (d.pair w).time i))
    (aim : ∀ w ∈ m.c.cords, ∀ i, Ev ((b.wire m (target w)).probe (f (target w)) (d.pair w) i =
      sp (v w i).x))
    {x} (hx : x ∈ m.c.sockets) :
    GraphBoost (J-1) ε ((b.wire m x).graph o.u (f x)) (grad (d.Q x q)) := by
  by_cases he : target x.cord = x
  · obtain ⟨w,hw,rfl⟩ : ∃ w ∈ m.c.cords, x = target w :=
      ⟨_,m.c.mem_sockets.mp hx,he.symm⟩
    refine (fast _ hx).pair (h.placed hw) ?_ (cd_grad h.layout hx _ _) (law w hw)
      (kick w hw) (time w hw) (aim w hw)
    intro t ht hit
    have hk := (h.layout.wing_hot hx (h.inward hx ht) hit).2
    rw [target_cord] at hk
    exact hk
  · refine (fast _ hx).silent
      (fun _ ht hit => he (h.layout.wing_hot hx (h.inward hx ht) hit).1) ?_
    cases x with
    | arm => exact (he rfl).elim
    | link e s => cases s with
      | unstable => exact (he rfl).elim
      | stable => exact h.layout.targetQ.stable e (m.c.link_mem_sockets.mp hx) q

variable {i : Terminal}
local notation "x" => Socket.arm (Arm.into i)
local notation "r" => b.wire m x

lemma cross [TailAPI] (hi : i ∈ m.c.terms) (ha : i.gate.Emits)
    {shot : Hy (Thread.Shot o.k o.j)}
    (fast : (r).Fast J d.heat ε o.u shot)
    (g : GraphBoost (J-1) ε ((r).graph o.u shot) (grad (d.Q x 0)))
    {t : Hy ℝ} (ht : Near (𝓝 (o.cross i)) t) :
    Ev (Clear o.j.P shot.G .unstable ((r).bridge shot) t
      (ray shot.G ((r).stamp shot) ((r).state shot) t)) := by
  refine fast.later g (h.layout.cross hi) ?_ ht
  change Function.Bijective (fun y =>
    (phaseD _ (o.u.time x) (o.u.state x 0) _ (_, _)).1)
  rw [Thread.time_zero,Thread.state_zero]
  exact h.layout.targetQ.proj i hi (m.c.mem_emitters.mpr ⟨m.c.mem_terms.mp hi,ha⟩)

end Fits
end Warp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Weak
