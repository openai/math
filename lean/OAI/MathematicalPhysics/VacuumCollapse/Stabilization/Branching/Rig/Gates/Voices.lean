module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates.Encounter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates

/-!
# The strong DAG

Translate the itinerary results and the cycle trap assertions of
the solver into intrinsic geometry, on a provisional program.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal proofs in a common setup.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates
open Set Filter Cal SmoothBranching.Geometry SmoothBranching.Code SmoothBranching.Rig.Strong SmoothBranching.Bichar
open SmoothBranching.Hb hiding Phase
open scoped Topology Matrix.Norms.Elementwise
sb_fix_matrix

def center (q : Program) (j : Node) : Shot := ⟨0, q.bridge j⟩
def wire (q : Program) (w : Cord) : Shot := ⟨q.time w, q.ray w⟩

/-- Step points are all near center. -/
def Nest (τ : Tune) (p : Player) (s : Shell) : Prop :=
  ∀ {z : Shot} {k t}, AlongStep τ p s z k t → rad (z.pos s t) < 0.01

variable [SiteCore]

open SmoothBranching.Ultra in
lemma Scene.nest [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI]
    {D : Reel} {τ : Hy Tune} {p : Hy Player} {s : Hy Shell} {B : Hy Settle}
    (h : Scene D τ p s B) : Ev (Nest τ p s) := by
  simp only [Nest, ev_forall, ev_imp]
  intro z k t a
  exact near_cavity (by ugrow [h.along_pos a, h.ρ])

structure Voices (D : Reel) (τ : Tune) (p : Player) (s : Shell) (R : ℝ)
    (q : Program) : Prop extends Records D τ p s R where
  nest : Nest τ p s
  cycle {j} : j ∈ τ.c.nodes → ∀ i, Press τ p s (center q j) ⟨.cy j, i⟩
  path {w i} : τ.Leg ⟨.path w 0, i⟩ → Press τ p s (wire q w) ⟨.path w 0, i⟩
  tail {x : Socket} : x ∈ τ.c.sockets → ∀ i,
    (x.side = .stable → (τ.fork x 0).i ≤ i) →
    (x.side = .unstable → i < (τ.fork x 0).i) →
    Press τ p s (wire q x.cord) ⟨.cy (x.bridge τ.c), i⟩
  normed_wire {w} : w ∈ τ.c.cords → normed (q.ray w) = q.ray w
  trip {j} : j ∈ τ.c.nodes → RoundTrip s.P s.i (q.bridge j)
  trap {j} : j ∈ τ.c.nodes → Trap τ p s.i j (q.bridge j)

variable {D : Reel} {τ : Tune} {p : Player} {s : Shell} {R : ℝ} {q : Program}

/-- Preliminary matching of program to medal. -/
structure Matches (τ : Tune) (k : Scorecard) (m : Medal) (q : Program) : Prop where
  time {w} : w ∈ τ.c.cords → q.time w = k.time τ w
  ray {w} : w ∈ τ.c.cords → q.ray w = normed (m.cord w)
  bridge {j} : j ∈ τ.c.nodes → q.bridge j = m.bridge j

theorem Matches.voices {k : Scorecard} {m : Medal} (hq : Matches τ k m q)
    (eg : k.g = s.i) {Λ η : ℝ} (g : m.Gold τ k Λ η) (h : Records D τ k.p s R)
    (hn : Nest τ k.p s) : Voices D τ k.p s R q := by
  have wirePress {w} (hw : w ∈ τ.c.cords) {t}
      (e : Touch k.p k.g τ.b⁻¹ (k.time τ w) (m.cord w) t) :
      Press τ k.p s (wire q w) t := by
    simpa only [Press, Tap, Touch, wire, hq.ray hw, hq.time hw, lives_normed, pRay_normed, eg] using e
  refine ⟨h, hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj i
    simp only [Press, Tap, center, hq.bridge hj, ← eg]
    exact g.cycle j hj i
  · intro w i l
    exact wirePress l.1 (g.path w l.1 i l)
  · intro x hx i e f
    exact wirePress (τ.c.mem_sockets.mp hx) (g.tail x hx i e f)
  · intro w hw
    rw [hq.ray hw, normed_normed]
  · intro j hj
    rw [hq.bridge hj, h.period, ← eg]
    exact (g.atBridge j hj).choose_spec.roundTrip
  · intro j hj
    rw [hq.bridge hj, ← eg]
    exact g.trap j hj

namespace Voices

variable (h : Voices D τ p s R q)
include h
variable {z y : Shot} {i j : Node} {k : Tick} {w : Cord}

lemma cycle_hit (hj : j ∈ τ.c.nodes) (a : ℤ) : Hit τ p s (center q j) ⟨.cy j, a⟩ :=
  h.hit hj (h.cycle hj a)

lemma distinct : InjOn q.bridge τ.c.nodes := by
  intro i hi j hj e
  have ec : center q i = center q j := by rw [center, e]; rfl
  have kk := h.cycle_hit hi 0
  rw [ec] at kk
  cases (h.rule _).hit_inj kk (h.cycle_hit hj 0) rfl; rfl

lemma center_along (hj : j ∈ τ.c.nodes) (t : ℝ) :
    ∃ k, AlongStep τ p s (center q j) k t :=
  h.along (h.past (i := j) ⟨0, fun _ _ => h.cycle_hit hj _⟩)
    (h.future (i := j) ⟨0, fun _ _ => h.cycle_hit hj _⟩) t

lemma center_gap (hj : j ∈ τ.c.nodes) (t : ℝ) : (center q j).gap s t < 0 :=
  (h.gap (h.center_along hj t).choose_spec).2

lemma seam_rad (hj : j ∈ τ.c.nodes) : rad (q.bridge j).1 < 0.01 := by
  let c := center q j
  change rad c.e.1 < _
  rw [← Shot.init_pos _ s]
  exact h.nest (h.center_along hj _).choose_spec

lemma entry {a} (j' : Hit τ p s z ⟨.cy j, a⟩) (hk : Hit τ p s z k)
    (nk : ¬k.row.Cycle) (e : k.i + 1 = a) :
    Trap.entry τ p s.i j z.start z.e a :=
  ⟨k, hk.step, nk, (h.rule _).join hk j' e, h.sound hk⟩

lemma exit {a} (j' : Hit τ p s z ⟨.cy j, a⟩) (hk : Hit τ p s z k)
    (nk : ¬k.row.Cycle) (e : a + 1 = k.i) :
    Trap.exit τ p s.i j z.start z.e a :=
  ⟨k, hk.step, nk, ((h.rule _).join j' hk e).symm, h.sound hk⟩

lemma barrier (z : Shot) : (diary τ p s z).Barrier τ.toScore := by
  intro k l j hk hl nk nl lt mid
  have a := mid (k.i+1) ⟨by omega, lt⟩
  have b := mid (l.i-1) ⟨by omega, by omega⟩
  refine (h.trap a.step).block (by omega) ?_ (h.entry a hk nk rfl)
    (h.exit b hl nl (by omega))
  rintro d ⟨lo, hi⟩
  exact h.sound (mid d ⟨by omega, by omega⟩)

/-! ## Tails -/

lemma fore_end (a : Fore τ p s z j) :
    EndsAt s.i .stable (q.bridge j) z.start z.e := by
  obtain ⟨n, r⟩ := a
  exact ((h.trap (r _ le_rfl).step).future (a := n) (fun i hi => h.sound (r i hi))).1

lemma rear_end (a : Rear τ p s z j) :
    EndsAt s.i .unstable (q.bridge j) z.start z.e := by
  obtain ⟨n, r⟩ := a
  exact ((h.trap (r _ le_rfl).step).past (a := n) (fun i hi => h.sound (r i hi))).1

lemma fore_peel (hk : Hit τ p s z k) (nk : ¬k.row.Cycle)
    (r : ∀ i > k.i, Hit τ p s z ⟨.cy j, i⟩) :
    j ∈ τ.c.nodes ∧ Peeled s.i .stable (q.bridge j) z.start z.e := by
  have a := r (k.i+1) (by omega)
  refine ⟨a.step, ((h.trap a.step).future ?_).2 (h.entry a hk nk rfl)⟩
  exact fun i hi => h.sound (r i (Int.add_one_le_iff.mp hi))

lemma rear_peel (hk : Hit τ p s z k) (nk : ¬k.row.Cycle)
    (r : ∀ i < k.i, Hit τ p s z ⟨.cy j, i⟩) :
    j ∈ τ.c.nodes ∧ Peeled s.i .unstable (q.bridge j) z.start z.e := by
  have a := r (k.i-1) (by omega)
  refine ⟨a.step, ((h.trap a.step).past ?_).2 (h.exit a hk nk (by omega))⟩
  exact fun i hi => h.sound (r i (Int.le_sub_one_iff.mp hi))

lemma future_fore (r : (diary τ p s z).Future) : ∃ j ∈ τ.c.nodes, Fore τ p s z j :=
  (h.rule z).future_cycle (h.barrier z) r

lemma past_rear (r : (diary τ p s z).Past) : ∃ j ∈ τ.c.nodes, Rear τ p s z j :=
  (h.rule z).past_cycle (h.barrier z) r

section
variable [HeaderFace] [EndAPI] {a : End}

lemma closed (hj : j ∈ τ.c.nodes) : ClosedRay s.P s.i (q.bridge j) :=
  ⟨h.trip hj, h.header.setting.periodic.pos,
    fun x => congrFun h.header.setting.periodic.metric x⟩

lemma unique {t e} (hi : i ∈ τ.c.nodes) (hj : j ∈ τ.c.nodes)
    (ei : EndsAt s.i a (q.bridge i) t e) (ej : EndsAt s.i a (q.bridge j) t e) : i = j :=
  h.distinct hi hj (ei.unique ej (h.closed hi) (h.closed hj))

lemma returns (hj : j ∈ τ.c.nodes) (ej : EndsAt s.i a (q.bridge j) z.start z.e) :
    ∃ᶠ t in a.limit, z.NearCenter s t := by
  have t : Tendsto (fun i : ℤ => i * s.P) a.towards a.limit := by
    have k := (h.closed hj).pos
    cases a
    · exact tendsto_intCast_atTop_atTop.atTop_mul_const' k
    · refine Tendsto.atBot_mul_const' k (tendsto_atBot.mpr fun x => ?_)
      exact (eventually_le_atBot ⌊x⌋).mono fun i hi => Int.le_floor.mp hi
  obtain ⟨e, l⟩ := (h.closed hj).endsAt_seam.mp ej
  have : a.towards.NeBot := by cases a <;> unfold End.towards <;> infer_instance
  exact t.frequently (e.and ((continuous_rad.tendsto _ |>.comp l.fst_nhds).eventually
    (gt_mem_nhds (h.seam_rad hj)))).frequently

lemma fore (hj : j ∈ τ.c.nodes) (ej : EndsAt s.i .stable (q.bridge j) z.start z.e) :
    Fore τ p s z j := by
  obtain ⟨i, hi, r⟩ := h.future_fore (h.frequent_future (h.returns hj ej))
  exact h.unique hi hj (h.fore_end r) ej ▸ r

lemma rear (hj : j ∈ τ.c.nodes) (ej : EndsAt s.i .unstable (q.bridge j) z.start z.e) :
    Rear τ p s z j := by
  obtain ⟨i, hi, r⟩ := h.past_rear (h.frequent_past (h.returns hj ej))
  exact h.unique hi hj (h.rear_end r) ej ▸ r

lemma links (u : rad z.e.2 = 1) (hi : i ∈ τ.c.nodes) (hj : j ∈ τ.c.nodes)
    (ei : EndsAt s.i .unstable (q.bridge i) z.start z.e)
    (ej : EndsAt s.i .stable (q.bridge j) z.start z.e) :
    (i = j ∧ z.e = pRay s.i 0 (q.bridge i) z.start) ∨
    (Adjacent τ.c i j ∧ Peeled s.i .unstable (q.bridge i) z.start z.e ∧
      Peeled s.i .stable (q.bridge j) z.start z.e) := by
  rcases (h.rule z).two_sided (h.barrier z) (h.past (h.rear hi ei)) (h.future (h.fore hj ej))
    with ⟨k, hk, r⟩ | ⟨l, hl, _, _, _, a, b, m, n⟩
  · obtain rfl := h.unique hi hk ei (h.rear_end ⟨0, fun _ _ => r _⟩)
    obtain rfl := h.unique hj hk ej (h.fore_end ⟨0, fun _ _ => r _⟩)
    exact .inl ⟨rfl, (normed_eq u).symm.trans ((h.trap hk).full (fun _ _ => h.sound (r _)))⟩
  · obtain ⟨hx, ex⟩ := h.rear_peel a id m
    obtain ⟨hy, ey⟩ := h.fore_peel b id n
    obtain rfl := h.unique hi hx ei ex.toEndsAt
    obtain rfl := h.unique hj hy ej ey.toEndsAt
    exact .inr ⟨⟨l, hl, rfl, rfl⟩, ex, ey⟩

lemma trunk_along (x : Rear τ p s z i) (v : Fore τ p s z j) (t : ℝ) :
    ∃ k, AlongStep τ p s z k t ∧ k.row.Trunk := by
  obtain ⟨k, a⟩ := h.along (h.past x) (h.future v) t
  exact ⟨k, a, (h.rule z).trunk (h.barrier z) (h.past x) (h.future v) a.hit⟩

theorem isolated : Isolated τ.c s.i q.bridge := by
  intro t e f _ _ i hi j hj ei ej both eq
  let z : Shot := ⟨t, e⟩
  let y : Shot := ⟨t, f⟩
  have x := h.rear (z := z) hi ei
  have v := h.fore (z := y) hj ej
  have p : z.pos s t = y.pos s t := (z.init_pos s).trans (eq.trans (y.init_pos s).symm)
  rcases both with ⟨k, hk, w⟩ | ⟨k, hk, w⟩
  · obtain ⟨l, a, b⟩ := h.trunk_along x (h.fore hk w) t
    exact h.reaches_forward x v a b (ej.lives t le_rfl) p
  · obtain ⟨l, a, b⟩ := h.trunk_along (h.rear hk w) v t
    exact h.reaches_backward x v a b (ei.lives t le_rfl) p.symm

theorem dag [Sheet.BasinAPI] [Sheet.LabelAPI] :
    DAG τ.c s.P Sector.R s.i s.sheet q.bridge where
  setting := h.header.setting
  gentle := ⟨_, h.header.gentle⟩
  bridge _ hj := h.trip hj
  distinct := h.distinct
  inside _ hj := h.center_gap hj
  past t e u m := by
    refine or_iff_not_imp_left.mpr fun n => ?_
    obtain ⟨i, hi, r⟩ := h.past_rear (h.frequent_past (Shot.past (x := ⟨t, e⟩) h.header u m n))
    exact ⟨i, hi, h.rear_end r⟩
  future t e u m := by
    refine or_iff_not_imp_left.mpr fun n => ?_
    obtain ⟨i, hi, r⟩ := h.future_fore (h.frequent_future (Shot.future (x := ⟨t, e⟩) h.header u m n))
    exact ⟨i, hi, h.fore_end r⟩
  links t e u _ hi _ hj ei ej := h.links (z := ⟨t, e⟩) u hi hj ei ej

end

/-! ## Wires and sockets -/

lemma path_hit {a : ℤ} (m : τ.Step ⟨.path w 0, a⟩) :
    Hit τ p s (wire q w) ⟨.path w 0, a⟩ :=
  h.hit m (h.path m.leg)

lemma some_path (hw : w ∈ τ.c.cords) :
    ∃ a, Hit τ p s (wire q w) ⟨.path w 0, a⟩ :=
  ⟨τ.lo w 0, h.path_hit ⟨hw, le_rfl, h.score.lo_lt_hi ..⟩⟩

lemma alive_wire (hw : w ∈ τ.c.cords) : (wire q w).Alive s (q.time w) := by
  obtain ⟨_, k⟩ := h.some_path hw
  exact k.start.inside.alive.init

lemma wire_unit (hw : w ∈ τ.c.cords) : rad (q.ray w).2 = 1 := by
  have e := (h.alive_wire hw).unit
  change rad (pRay _ (q.time w) (q.ray w) (q.time w)).2 = 1 at e
  rwa [pRay_self, h.normed_wire hw] at e

lemma socket {x} (hx : x ∈ τ.c.sockets) :
    Peeled s.i x.side (q.bridge (x.bridge τ.c)) (q.time x.cord) (q.ray x.cord) := by
  have m := τ.c.mem_sockets.mp hx
  have j := h.score.valid.socket_bridge hx
  have l := h.score.lo_lt_hi x.cord 0
  cases e : x.side
  · refine (h.fore_peel (h.path_hit (a := τ.hi x.cord 0 - 1)
      ⟨m, Int.le_sub_one_iff.mpr l, sub_one_lt _⟩) id ?_).2
    intro i hi
    refine h.hit j (h.tail hx i ?_ ?_)
    · simp only [Score.fork, Score.switch, e]; simpa using Int.sub_one_lt_iff.mp hi
    · rw [e]; simp
  · refine (h.rear_peel (h.path_hit (a := τ.lo x.cord 0) ⟨m, le_rfl, l⟩) id ?_).2
    intro i hi
    refine h.hit j (h.tail hx i ?_ ?_)
    · rw [e]; simp
    · intro _; simpa only [Score.fork, Score.switch, ite_eq_left e] using hi

/-! ## Distinctness (including echoes) -/

lemma path_unique (hw : w ∈ τ.c.cords) (hk : Hit τ p s (wire q w) k) (nk : ¬k.row.Cycle) :
    k.row = .path w 0 :=
  (h.rule _).path_unique (h.barrier _) hk (h.some_path hw).choose_spec nk id

variable [HeaderFace]

lemma song (d : ℤ) : Chorus s (d * s.P) := (chorus h.header).int_mul d

lemma echo_visit (ik : Visit τ p s z k) (d : ℤ) :
    Visit τ p s (z.echo (d * s.P)) (τ.shift d k) := by
  have hk := ik.spot.corner.post
  constructor
  · simpa using ik.spot
  · rw [h.echo_stamp hk, ← h.period]
    exact ⟨(z.echo_alive (h.song d) _).mpr ik.inside.alive,
      (z.echo_gap (h.song d) _).trans_le ik.inside.le⟩
  · rw [offset, h.echo_stamp hk, h.echo_z hk, sp_add, sp_tx, add_zero, ← h.period, z.echo_pos (h.song d)]
    exact ik.gap

lemma echo_hit (ik : Hit τ p s z k) (d : ℤ) :
    Hit τ p s (z.echo (d * s.P)) (τ.shift d k) := by
  constructor
  · simpa using ik.step
  · rw [Score.place_shift]
    exact h.echo_visit ik.start d
  · rw [Score.succ_shift, Score.place_shift]
    exact h.echo_visit ik.finish d

lemma wire_unique (hw : w ∈ τ.c.cords) {u} (hu : u ∈ τ.c.cords) (n : ℤ)
    (a : q.followsTo s.i w (q.time u + n * s.P))
    (e : q.along s.i w (q.time u + n * s.P) = q.ray u) : w = u := by
  let y := wire q w
  let z := (wire q u).echo (n * s.P)
  have ya : y.Alive s z.start := a
  have za : z.Alive s z.start := ((wire q u).echo_alive (h.song n) _).mpr (h.alive_wire hu)
  have meet : z.atTime s z.start = y.atTime s z.start :=
    (z.init s).trans ((h.normed_wire hu).trans e.symm)
  have pass {k} (v : Visit τ p s z k) : Visit τ p s y k := by
    obtain ⟨t, m⟩ := za.same ya meet v.inside.alive
    refine ⟨v.spot, ⟨t, ?_⟩, ?_⟩
    · rw [Shot.gap, Shot.point, Shot.pos, ← m]
      exact v.inside.le
    · rw [offset, Shot.pos, ← m]
      exact v.gap
  obtain ⟨i, l⟩ := h.some_path hu
  have m := h.echo_hit l n
  have k := h.path_unique hw ⟨m.step, pass m.start, pass m.finish⟩ id
  exact (Rig.Row.path.inj k.symm).1

/-! ## Arms -/

variable [EndAPI] {i : Terminal} {g : Gate}

lemma terminal_press {a : Arm} (ha : a ∈ τ.c.arms) :
    Press τ p s (wire q (.arm a)) (τ.armLeg a 0) := by
  have l := h.score.armLeg_leg ha 0
  cases a <;> exact h.path l

lemma terminal {a : Arm} (ha : a ∈ τ.c.arms) :
    Visit τ p s (wire q (.arm a)) (τ.terminal a 0) := by
  have m := h.visit (h.score.armLeg_leg ha 0) (h.terminal_press ha)
  have t := h.score.terminal_spot ha 0
  rw [← t.fixed]
  cases a
  · exact m .future t.corner
  · specialize m .past
    rw [Tick.tip, Score.succ_armLeg_away] at m
    exact m t.corner

local notation "I" i:arg => wire q (inCord i)
local notation "O" g:arg => wire q (outCord g)

lemma in_rear (hi : i ∈ τ.c.terms) : Rear τ p s (I i) (τ.c.tip i) :=
  h.rear (h.score.valid.tip_mem hi)
    (h.socket (x := .arm (.into i)) (by simpa)).toEndsAt

lemma out_fore (hg : g ∈ τ.c.emitters) : Fore τ p s (O g) g.start :=
  h.fore (h.score.valid.start_mem hg)
    (h.socket (x := .arm (.away g)) (by simpa)).toEndsAt

variable {t u : ℝ}

lemma in_clear (hi : i ∈ τ.c.terms) (lt : p.stamp (τ.terminal (.into i) 0) ≤ t) (le : t ≤ u) :
    Clear τ p s (I i) t u :=
  (Clear.iff_trace le).mpr fun _ v e =>
    e.1.not_ge (((h.rule _).last (h.terminal (τ.c.into_mem_arms.mpr hi)) v).trans lt)

lemma out_clear (hg : g ∈ τ.c.emitters) (lt : u ≤ p.stamp (τ.terminal (.away g) 0)) (le : t ≤ u) :
    Clear τ p s (O g) t u :=
  (Clear.iff_trace le).mpr fun _ v e =>
    e.2.not_ge (lt.trans ((h.rule _).first (h.terminal (τ.c.away_mem_arms.mpr hg)) v))

lemma in_along (hi : i ∈ τ.c.terms) (le : t ≤ p.stamp (τ.terminal (.into i) 0)) :
    ∃ k, AlongStep τ p s (I i) k t :=
  h.along_before (h.past (h.in_rear hi)) (h.terminal (τ.c.into_mem_arms.mpr hi)) le

lemma out_along (hg : g ∈ τ.c.emitters) (le : p.stamp (τ.terminal (.away g) 0) ≤ t) :
    ∃ k, AlongStep τ p s (O g) k t :=
  h.along_after (h.future (h.out_fore hg)) (h.terminal (τ.c.away_mem_arms.mpr hg)) le

lemma in_term_neg (hi : i ∈ τ.c.terms) :
    (I i).gap s (p.stamp (τ.terminal (.into i) 0)) < 0 :=
  (h.gap (h.in_along hi le_rfl).choose_spec).2

lemma in_term (hi : i ∈ τ.c.terms) : (I i).In s (p.stamp (τ.terminal (.into i) 0)) :=
  (h.terminal (τ.c.into_mem_arms.mpr hi)).inside

lemma in_cross (hi : i ∈ τ.c.terms) : ∃ u, (I i).Cross s u := by
  let v := p.stamp (τ.terminal (.into i) 0)
  refine ((h.in_term hi).cross_or_all h.header).resolve_right ?_
  intro all
  obtain ⟨C, m⟩ := h.limit
  obtain ⟨t, gt⟩ := exists_gt (max v (v+C))
  have le := (max_lt_iff.mp gt).1.le
  have b := m ⟨(all v).alive, h.nest (h.in_along hi le_rfl).choose_spec⟩ (all t) le
    (h.in_clear hi le_rfl le)
  linarith only [b, (max_lt_iff.mp gt).2]

variable [Lor.PathCalc] [Sheet.BasinAPI]

lemma in_cross_lt (hi : i ∈ τ.c.terms) (ct : (I i).Cross s t) :
    p.stamp (τ.terminal (.into i) 0) < t :=
  ct.lt h.header (h.in_term hi).alive (h.in_term_neg hi)

lemma in_cross_unique (hi : i ∈ τ.c.terms) (ct : (I i).Cross s t) (cu : (I i).Cross s u) :
    t = u :=
  ct.unique h.header cu (h.in_term hi).alive (h.in_term_neg hi).ne

lemma out_in (hg : g ∈ τ.c.emitters) (t : ℝ) : (O g).In s t :=
  let a := h.gap (h.out_along hg (le_max_left _ t)).choose_spec
  a.1.past h.header (le_max_right ..)

lemma out_neg (hg : g ∈ τ.c.emitters) (t : ℝ) : (O g).gap s t < 0 :=
  let a := h.gap (h.out_along hg (le_max_left _ t)).choose_spec
  a.1.past_neg h.header a.2 (le_max_right ..)

end Voices

/-- A hypothesis of gate isolation. -/
structure Duet (q : Program) (s : Shell) (i : Terminal) (g : Gate) (t u : ℝ) : Prop where
  echo : ∃ n : ℤ, u = t + n * s.P
  alive : (wire q (inCord i)).Alive s t
  same : (wire q (inCord i)).pos s t = (wire q (outCord g)).pos s u

namespace Voices

variable [HeaderFace] [EndAPI] [Lor.PathCalc] [Sheet.BasinAPI]
    {i : Terminal} {g : Gate} {t u : ℝ} {k : Tick}
    (h : Voices D τ p s R q) (hi : i ∈ τ.c.terms) (hg : g ∈ τ.c.emitters)
    (m : Duet q s i g t u)
include h hi hg m
local notation "Y" => wire q (inCord i)
local notation "Z" => wire q (outCord g)

lemma duet_gap : (Y).gap s t = (Z).gap s u := by
  obtain ⟨n, e⟩ := m.echo
  rw [Shot.gap, Shot.gap, Shot.point, Shot.point, m.same, e, (h.song n).gap]

lemma duet_in : (Y).In s t := ⟨m.alive, (h.duet_gap hi hg m).trans_le (h.out_in hg u).le⟩

lemma duet_input (l : AlongStep τ p s Y k t) : k.row = .path (inCord i) 0 := by
  refine h.path_unique (by simpa [inCord]) l.hit ?_
  intro c
  have tr : k.row.Trunk := by rcases k with ⟨_|_, _⟩; trivial; contradiction
  obtain ⟨n, e⟩ : ∃ n : ℤ, t = u + n * s.P := by
    obtain ⟨n, e⟩ := m.echo
    exact ⟨-n, by rw [e, Int.cast_neg]; ring⟩
  have j := h.score.valid.start_mem hg
  have f : Fore τ p s ((Z).echo (n*s.P)) g.start :=
    h.fore j ((h.fore_end (h.out_fore hg)).echo (h.closed j) n)
  have r : τ.c.Reaches (τ.c.tip i) g.start := by
    refine h.reaches_forward (h.in_rear hi) f l tr ?_ ?_
    · rw [e, (Z).echo_alive (h.song n)]
      exact (h.out_in hg u).alive
    · rw [m.same, e, (Z).echo_pos (h.song n)]
  cases r.of_tip

lemma duet_output (l : AlongStep τ p s Z k u) : k.row = .path (outCord g) 0 := by
  refine h.path_unique (by simpa [outCord]) l.hit ?_
  intro c
  have tr : k.row.Trunk := by rcases k with ⟨_|_, _⟩; trivial; contradiction
  obtain ⟨n, e⟩ := m.echo
  have j := h.score.valid.tip_mem hi
  have f : Rear τ p s ((Y).echo (n*s.P)) (τ.c.tip i) :=
    h.rear j ((h.rear_end (h.in_rear hi)).echo (h.closed j) n)
  have r : τ.c.Reaches (τ.c.tip i) g.start := by
    refine h.reaches_backward f (h.out_fore hg) l tr ?_ ?_
    · rw [e, (Y).echo_alive (h.song n)]
      exact m.alive
    · rw [← m.same, e, (Y).echo_pos (h.song n)]
  cases r.of_tip

end Voices
end

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates
open Set Filter Cal SmoothBranching.Geometry SmoothBranching.Code SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Hb hiding Phase
open scoped Topology Matrix.Norms.Elementwise
sb_fix_matrix

/-! ## Solo register

Suppose we have a program provisionally matched also at the gates, in
the limit against the reel. Follow each arm shot after its terminal
encounter (before it in case of a target). There's a completely free
stretch. Here we do the macroscopic tests including Gap G. We allow
comparison between any two different arm paths at a logic gate when
at least one is on its free stretch nearby; in particular, when the
other is still along its short-step path, not yet on its free stretch,
its effective motion over long enough times resembles slow or stopped
motion. The late target case requires a tangential approach hypothesis,
to be supplied later.
-/

abbrev solo (q : Program) (a : Arm) : Shot := wire q (.arm a)

def Free (τ : Tune) (a : Arm) (t : ℝ) : Prop :=
  match a with
  | .into i => τ.termTime (.into i) ≤ t
  | .away g => t ≤ τ.termTime (.away g)

def Dock (τ : Tune) (p : Player) (s : Shell) (q : Program) (a : Arm) (t : ℝ) : Prop :=
  ¬Free τ a t ∧ ∃ k, AlongStep τ p s (solo q a) k t ∧ k.row = .path (.arm a) 0

def post (s : Shell) (l : Gate) (t : ℝ) : V 3 :=
  if l.Emits then 0 else (s.red t).1

variable [SiteCore]

structure Register (D : Reel) (τ : Hy Tune) (p : Hy Player) (s : Hy Shell)
    (B : Hy Settle) (q : Hy Program) : Prop extends Scene D τ p s B where
  voices : Ev (Voices D τ p s B.R q)
  time : Ev (∀ l ∈ τ.c.gates, q.gateTime l = τ.gateTime D.w l)
  post : Ev (∀ a ∈ τ.c.arms, (q.ray (.arm a)).1 = post s a.gate (q.gateTime a.gate))
  solo_near {a} : a ∈ D.c.arms → Near (𝓝 (normed (D.seat a))) (q.ray (.arm a))

/-- Within free register and bounded elapsed. -/
structure Short (τ : Hy Tune) (s : Hy Shell) (q : Hy Program) (a : Arm) (t : Hy ℝ) : Prop where
  free : Ev (Free τ a t)
  inside : Ev ((solo q a).In s t)
  bounded : t - bar τ a.gate ≲ 1

/-- Within bounded free register or still along the arm path. -/
def Zone (τ : Hy Tune) (p : Hy Player) (s : Hy Shell) (q : Hy Program) (a : Arm) (t : Hy ℝ) : Prop :=
  Short τ s q a t ∨ Ev (Dock τ p s q a t)

variable [HeaderFace] [EndAPI] [Lor.PathCalc] [Sheet.BasinAPI]
variable {D : Reel} {τ : Hy Tune} {p : Hy Player} {s : Hy Shell}
    {B : Hy Settle} {q : Hy Program} {t u : Hy ℝ} {a b : Arm} {i : Terminal} {g : Gate}
namespace Register

variable (h : Register D τ p s B q)
include h
local notation "G" l:arg => τ.gateTime D.w l
local notation "S" a:arg => solo q a

lemma term_mem (hi : i ∈ D.c.terms) : Ev (i ∈ τ.c.terms) := h.circuit.mono fun e => e.symm ▸ hi
lemma emitter (hg : g ∈ D.c.emitters) : Ev (g ∈ τ.c.emitters) := h.circuit.mono fun e => e.symm ▸ hg

variable (ha : a ∈ D.c.arms)
include ha

lemma term_stamp : Ev (p.stamp (τ.terminal a 0) = τ.termTime a) := by
  filter_upwards [h.booth.opens, h.arm ha] with i o ha
  simpa using o.term ha 0

lemma gate_eq : Ev (q.gateTime a.gate = G a.gate) := by
  filter_upwards [h.time, h.arm ha] with i t ha using t _ (τ.c.mem_arms.mp ha).1

lemma gate_free : Ev (Free τ a (G a.gate)) := by
  have w := h.reel.write.time
  filter_upwards [h.e_pos] with j e
  cases a with
  | into i =>
    rw [Free, termTime, gateTime, lag, Reel.time]
    split <;> simp [Half.sign, e.le, w.le]
  | away g =>
    have l : (Arm.away g).gate.Emits :=
      (D.c.mem_emitters.mp (D.c.away_mem_arms.mp ha)).2
    rw [Free, termTime, gateTime, lag, Reel.time, ite_eq_left l, ite_eq_left l]
    simpa [Half.sign] using e.le

lemma gate_ray : Ev ((S a).atTime s (G a.gate) = q.ray (.arm a)) := by
  filter_upwards [h.gate_eq ha, h.arm ha, h.voices] with i e ha v
  rw [← e]
  exact ((S a).init s).trans (v.normed_wire (τ.c.arm_mem_cords.mpr ha))

lemma gate_pos : Ev ((S a).pos s (G a.gate) = Gates.post s a.gate (G a.gate)) := by
  filter_upwards [h.gate_eq ha, h.arm ha, h.gate_ray ha, h.post] with i e ha r v
  rw [Shot.pos, r, ← e]; exact v _ ha

lemma gate_gap : Ev (if a.gate.Emits then (S a).gap s (G a.gate) < 0 else (S a).gap s (G a.gate) = 0) := by
  filter_upwards [h.gate_pos ha, h.header] with i e hd
  split
  · rename_i l
    exact Shot.small hd (by rw [e, Gates.post, ite_eq_left l]; norm_num)
  · rename_i l
    rw [Shot.gap, Shot.point, e, Gates.post, ite_eq_right l]
    exact red_gap hd _

lemma gate_in : Ev ((S a).In s (G a.gate)) := by
  filter_upwards [h.gate_eq ha, h.arm ha, h.voices, h.gate_gap ha] with i e ha v g
  constructor
  · rw [← e]; exact v.alive_wire (τ.c.arm_mem_cords.mpr ha)
  · split at g <;> exact g.le

lemma gate_at : At (S a) s (G a.gate) (bar τ a.gate)
    (D.time a.gate) (D.x a.gate, dir (D.mom a)) :=
  ⟨clockGate .., (h.solo_near ha).congr ((h.gate_ray ha).mono fun e => e.symm)⟩

lemma terminal : Ev (Visit τ p s (S a) (τ.terminal a 0)) := by
  filter_upwards [h.arm ha, h.voices] with i ha v using v.terminal ha

lemma term_in : Ev ((S a).In s (τ.termTime a)) := by
  filter_upwards [h.term_stamp ha, h.terminal ha] with i e v using e ▸ v.inside

lemma term_pos : ‖(S a).pos s (τ.termTime a)‖ ≲ τ.ρ :=
  (h.near_visit (h.terminal ha)).congr ((h.term_stamp ha).mono fun e => by rw [e]) (.of_forall rfl)

lemma clear (ft : Ev (Free τ a t)) (fu : Ev (Free τ a u)) :
    Ev (Clear τ p s (S a) t u) := by
  filter_upwards [ft, fu, h.arm ha, h.term_stamp ha, h.voices] with j t' u' ha e v
  suffices c : Clear τ p s (S a) (min t u) (max t u) from fun k l m =>
    c k l (by rw [uIoo_of_le (min_le_max : min t u ≤ max t u)]; exact m)
  cases a with
  | into i => exact v.in_clear (τ.c.into_mem_arms.mp ha) (e ▸ le_min t' u') min_le_max
  | away g => exact v.out_clear (τ.c.away_mem_arms.mp ha) (e ▸ max_le t' u') min_le_max

lemma sweep (ft : Ev (Free τ a t)) (lt : Ev ((S a).In s t)) :
    Stretch D (S a) s (G a.gate) t :=
  h.stretch (h.gate_in ha) lt (h.clear ha (h.gate_free ha) ft)

lemma track (st : Short τ s q a t) :
    Stretch D (S a) s (G a.gate) t :=
  h.sweep ha st.free st.inside

lemma elapsed (st : Short τ s q a t) : t - (G a.gate) ≲ 1 := by
  simp only [gateTime, add_comm (D.time a.gate), ← sub_sub]
  vgrow [st.bounded]

omit ha h in
lemma term_free (τ : Hy Tune) (a : Arm) : Ev (Free τ a (τ.termTime a)) := by
  cases a <;> exact .of_forall le_rfl

omit ha in
lemma short_in (hi : i ∈ D.c.terms)
    (ft : Ev (Free τ (.into i) t)) (lt : Ev ((S (.into i)).In s t)) :
    Short τ s q (.into i) t := by
  have hai := D.c.into_mem_arms.mpr hi
  have ti := h.term_in hai
  have k := h.stretch ti lt (h.clear hai (term_free ..) ft)
  have r := h.term_pos hai
  have d := k.finite h.sky ft ((ti.mono fun i => i.alive).and (near_cavity (by ugrow [r, h.ρ])))
  refine ⟨ft, lt, ?_⟩
  conv_lhs => enter [j]; rw [← sub_add_sub_cancel _ (τ.termTime (.into i))]
  vgrow [d, finite (h.term (.into i))]

omit ha in
lemma crossing (hi : i ∈ D.c.terms) (ct : Ev ((S (.into i)).Cross s t)) :
    Short τ s q (.into i) t := by
  apply h.short_in hi _ (ct.mono fun c => c.inside)
  filter_upwards [ct, h.voices, h.term_mem hi, h.term_stamp (D.c.into_mem_arms.mpr hi)]
    with j c v i' e
  rw [Free, ← e]
  exact (v.in_cross_lt i' c).le

variable (la : a.gate.Emits)
include la

lemma logic_pos : Ev ((S a).pos s (G a.gate) = 0) :=
  (h.gate_pos ha).mono fun e => by rw [e, Gates.post, ite_eq_left la]

lemma logic_at : At (S a) s (G a.gate) (bar τ a.gate) 0 (0, dir (D.mom a)) := by
  simpa only [Reel.time, Reel.x, ite_eq_left la] using h.gate_at ha

lemma oblique : Oblique (dir (D.mom a)) :=
  (h.reel.oblique ha la).smul (inv_pos.mpr (rad_pos_iff.mpr (h.reel.mom_ne ha)))

lemma logic_off (st : Short τ s q a t) :
    ¬ ‖(S a).pos s t - (s.red t).1‖ ≺ 1 :=
  (h.track ha st).logic_off_red h.sky (h.base _) (h.logic_at ha la)
    (h.oblique ha la) (h.elapsed ha st)

omit la

lemma no_faint (st : Short τ s q a t) :
    ¬ Faint s t ((S a).pos s t) := by
  by_cases l : a.gate.Emits
  · exact fun f => h.logic_off ha l st f.close
  have e := h.gate_at ha
  have m := (h.reel.line ha).smul (inv_pos.mpr (rad_pos_iff.mpr (h.reel.mom_ne ha)))
  rw [Reel.time, Reel.x, ite_eq_right l, ite_eq_right l] at e m
  exact h.sky.write_faint (h.track ha st) (h.base _) m e
    ((h.gate_pos ha).mono fun e => by rw [e, Gates.post, ite_eq_right l]) (h.elapsed ha st)

omit ha in
private lemma dock_along (d : Ev (Dock τ p s q a t)) :
    ∃ k : Hy Tick, Ev (AlongStep τ p s (S a) k t) ∧ Ev (k.row = .path (.arm a) 0) := by
  obtain ⟨k, a⟩ := ev_exists.mp (d.mono fun d => d.2)
  exact ⟨k, ev_and.mp a⟩

omit ha in
lemma dock_pos (d : Ev (Dock τ p s q a t)) : ‖(S a).pos s t‖ ≲ τ.ρ :=
  h.along_pos (h.dock_along d).choose_spec.1

lemma safe_zone (z : Zone τ p s q a t) : ¬ Faint s t ((S a).pos s t) := by
  rcases z with st | d
  · exact h.no_faint ha st
  · exact fun f => h.sky.faint_large f (by ugrow [h.dock_pos d, h.ρ])

/-! ## Detecting the slot -/

omit h ha in
private lemma slot_index {τ : Tune} {a : Arm} {k : Tick} (ck : τ.Corner k)
    (ek : k.row = .path (.arm a) 0) :
    |k.i - τ.cue (.gate a.gate) * τ.n| ≤ τ.n := by
  rw [Score.Corner, ek] at ck
  obtain ⟨-, lo, hi⟩ := ck
  simp only [Score.hi, Score.lo, Score.center, ScorePlan.beat_zero, Cord.bar] at lo hi
  rw [abs_le]
  split at lo <;> rename_i e
  · rw [ite_eq_left e] at hi
    omega
  · rw [ite_eq_right e] at hi
    omega

omit h ha in
private lemma slot_tap {τ : Tune} {a : Arm} {k : Tick}
    (hn : (0 : ℝ) < τ.n) (hp : 0 < τ.H)
    (ck : τ.Corner k) (ek : k.row = .path (.arm a) 0) :
    |τ.tap k.i - bar τ a.gate| ≤ τ.H := by
  have ci : |(k.i : ℝ) - τ.cue (.gate a.gate) * τ.n| ≤ τ.n := by
    exact_mod_cast slot_index ck ek
  rw [bar, Tune.tap, div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have cm := mul_le_mul_of_nonneg_left ci hp.le
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp] at cm
  convert cm using 2; ring

omit ha in
lemma slot_span (z : Zone τ p s q a t) : Ev (|t - bar τ a.gate| < 2 * τ.H) := by
  rcases z with st | d
  · ugrow [st.bounded, h.H, h.H_pos]
  obtain ⟨k, v, e⟩ := h.dock_along d
  have ck := v.mono fun k => k.hit.step.start
  have m : t - τ.tap k.i ≲ τ.e := by
    conv_lhs => enter [j]; rw [← sub_add_sub_cancel _ (p.stamp k)]
    vgrow [h.along_time v, h.booth.setting.timing ck]
  have em : Ev (|t - τ.tap k.i| < τ.H) := by ugrow [m, h.H, h.e, h.H_pos]
  filter_upwards [h.score, h.H_pos, ck, e, em] with j g hp ck e em
  rw [two_mul]
  have hn : (0:ℝ) < τ.n := by exact_mod_cast lt_of_lt_of_le (by decide) g.length
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le em (slot_tap hn hp ck e))

lemma identify (hb : b ∈ D.c.arms)
    (za : Zone τ p s q a t) (zb : Zone τ p s q b u)
    {n : Hy ℤ} (echo : Ev (u = t + n * s.P)) :
    a.gate = b.gate ∧ Ev (n = 0) ∧ Ev (t = u) := by
  suffices Ev (a.gate = b.gate ∧ n = 0 ∧ t = u) by simpa only [ev_and, ev_const] using this
  filter_upwards [h.arm ha, h.arm hb, h.slot_span za, h.slot_span zb, h.score, echo, h.period, h.per, h.H_pos]
    with j ha hb sa sb g e per eq hp
  rw [e, per, eq] at sb
  rw [abs_lt, bar] at sa sb
  have l : |τ.beat (.gate a.gate) n - τ.beat (.gate b.gate) 0| < 4 := by
    rw [ScorePlan.beat_zero, ScorePlan.beat, abs_lt]
    constructor
    · have : (-4:ℝ) < τ.cue (.gate a.gate) + n * τ.K - τ.cue (.gate b.gate) := by
        apply lt_of_mul_lt_mul_right _ hp.le; linarith only [sa.2, sb.1]
      exact_mod_cast this
    · have : (τ.cue (.gate a.gate) : ℝ) + n * τ.K - τ.cue (.gate b.gate) < 4 := by
        apply lt_of_mul_lt_mul_right _ hp.le; linarith only [sa.1, sb.2]
      exact_mod_cast this
  obtain ⟨l, g⟩ := g.beat_spacing (b := .gate a.gate) (b' := .gate b.gate)
    (τ.c.mem_arms.mp ha).1 (τ.c.mem_arms.mp hb).1 l
  exact ⟨Bar.gate.inj l, g, by simp [e, g]⟩

/-! ## Meeting a shot still along its arm path -/

local notation "velOf" a:arg => speed D.g 0 (0, dir (D.mom a))

include la

lemma logic_chord (ft : Ev (Free τ a t)) (lt : Ev ((S a).In s t))
    (xt : ‖(S a).pos s t‖ ≺ 1) :
    ‖(S a).pos s t - (t-(G a.gate)) • velOf a‖ ≺₀ t-(G a.gate) := by
  have k := h.sweep ha ft lt
  have at' := h.logic_at ha la
  have rt := (k.cavity h.sky (tiny_zero.mp at'.pos) xt).1
  intro ε hε
  filter_upwards [h.logic_pos ha la, k.chord h.sky (h.base _) at' (at'.time.bump rt) hε] with j e m
  rwa [e, sub_zero] at m

omit la in
lemma dock_time (d : Ev (Dock τ p s q a t)) :
    Ev (τ.termTime a - (G a.gate) ∈ uIcc 0 (t-(G a.gate))) := by
  filter_upwards [h.gate_free ha, d] with j f d
  cases a with
  | into i => exact mem_uIcc.mpr (.inr ⟨sub_le_sub_right (not_le.mp d.1).le _, sub_nonpos.mpr f⟩)
  | away g => exact mem_uIcc.mpr (.inl ⟨sub_nonneg.mpr f, sub_le_sub_right (not_le.mp d.1).le _⟩)

lemma dock_chord (d : Ev (Dock τ p s q a t)) :
    ‖(S a).pos s t - (τ.termTime a-(G a.gate)) • velOf a‖ ≺₀ t-(G a.gate) := by
  have xt := h.term_pos ha
  have c := h.logic_chord ha la (term_free ..) (h.term_in ha) (by ugrow [xt, h.ρ])
  have rt : τ.termTime a - (G a.gate) ≲ t-(G a.gate) := by
    have u : Ev (|τ.termTime a - (G a.gate)| ≤ |t-(G a.gate)|) := by
      filter_upwards [h.dock_time ha d] with j m
      rcases mem_uIcc.mp m with ⟨l, r⟩ | ⟨l, r⟩ <;> simpa using abs_le_max_abs_abs l r
    ugrow [u]
  have re : τ.e ≲ τ.termTime a - (G a.gate) := by
    simp only [termTime, gateTime, Reel.time, lag, ite_eq_left la, zero_add, add_sub_cancel_right]
    cases a <;> simp only [Arm.gateSide, Half.sign] <;> ugrow []
  obtain ⟨k, v, e⟩ := h.dock_along d
  have diff := h.booth.setting.arm (v.mono fun k => k.hit.step.start) e
  have term := h.term_stamp ha
  have dr := h.along_time v
  have ds : p.stamp k - p.stamp (τ.terminal a 0) ≲ t-(G a.gate) := by
    conv_lhs =>
      enter [j]; rw [← sub_sub_sub_cancel_left _ _ t]
      enter [1]; rw [← sub_sub_sub_cancel_right _ _ (G a.gate)]
    have ee := term.mono fun e => congrArg (· - (G a.gate)) e
    vgrow [ee, dr, re, rt]
  simp only [dist_eq_norm] at diff
  have o := h.offset_visit (h.terminal ha)
  have ot : ‖(S a).pos s (τ.termTime a) - sp (p.z (τ.terminal a 0))‖ ≺ τ.e := by
    have : ‖(S a).pos s (τ.termTime a) - sp (p.z (τ.terminal a 0))‖ ≲ buffer τ :=
      o.congr (term.mono fun e => by rw [e]) (.of_forall rfl)
    ugrow [this, h.thin, h.b₁, h.eu]
  conv_lhs =>
    enter [j, 1]; rw [← sub_add_sub_cancel _ (sp (p.z k))]
    enter [2]; rw [← sub_add_sub_cancel _ (sp (p.z (τ.terminal a 0)))]
    enter [2]; rw [← sub_sub_sub_cancel_left _ _ ((S a).pos s (τ.termTime a))]
  vgrow [h.along_offset v, diff, h.de, h.ρ, rt, re, c, ds, ot]

variable [Sheet.ArenaAPI]

lemma logic_split (hb : b ∈ D.c.arms) (ne : a ≠ b) (eq : a.gate = b.gate)
    (st : Short τ s q a t) (zb : Zone τ p s q b t)
    (meet : Ev ((S a).pos s t = (S b).pos s t)) :
    Ev (t = G a.gate) := by
  have lb := eq ▸ la
  have m := h.logic_at ha la
  have dn : dir (dir (D.mom a)) ≠ dir (dir (D.mom b)) := by
    rw [dir_dir, dir_dir]; exact h.reel.logic_sep ha hb ne eq la
  rcases zb with sb|d
  · have mb := h.logic_at hb lb
    have kb := h.track hb sb
    have xb := h.logic_pos hb lb
    rw [← eq] at mb kb xb
    exact (h.track ha st).logic_separate h.sky (h.base _) m kb mb dn
      (((h.logic_pos ha la).and xb).mono fun z => z.1.trans z.2.symm) (h.elapsed ha st) meet
  · have xp := h.dock_pos d
    have ca := h.logic_chord ha la st.free st.inside (by vgrow [meet, xp, h.ρ])
    have dt := h.dock_time hb d
    have cb := h.dock_chord hb lb d
    rw [← eq] at dt cb
    have cb' : ‖(S a).pos s t - (τ.termTime b-(G a.gate)) • velOf b‖ ≺₀ t-(G a.gate) := by
      intro _ e
      filter_upwards [meet, cb e] with j m c
      rwa [m]
    refine (stops ?_ ca cb' dt).mono fun e => sub_eq_zero.mp e
    intro r hr ov
    apply dn
    exact vel_overlap (by simpa using h.reel.logic.sliced) (vertex h.reel.host 0).time
      (h.oblique ha la).1.1 (h.oblique hb lb).1.1 hr ov

omit ha la

omit h in
lemma zone_congr (z : Zone τ p s q a t) (e : Ev (t = u)) : Zone τ p s q a u := by
  rcases z with ⟨f, i, l⟩ | d
  · refine .inl ⟨?_, ?_, l.congr (e.mono fun e => congrArg (· - _) e) (.of_forall rfl)⟩
    · filter_upwards [e, f] with j e f; rwa [← e]
    · filter_upwards [e, i] with j e i; rwa [← e]
  · right; filter_upwards [e, d] with j e d; rwa [← e]

lemma different (hi : i ∈ D.c.terms) {j : Terminal} (hj : j ∈ D.c.terms)
    (ct : Ev ((S (.into i)).Cross s t)) (cu : Ev ((S (.into j)).Cross s u))
    {n : Hy ℤ} (echo : Ev (u = t + n*s.P))
    (meet : Ev ((S (.into i)).pos s t = (S (.into j)).pos s u)) :
    i = j ∨ (i.gate = j.gate ∧ i.gate.kind = .write) := by
  have si := h.crossing hi ct
  have sj := h.crossing hj cu
  have ai := D.c.into_mem_arms.mpr hi
  have aj := D.c.into_mem_arms.mpr hj
  obtain ⟨eq, -, tu⟩ := h.identify ai aj (.inl si) (.inl sj) echo
  by_cases l : i.gate.Emits
  · left
    by_contra ne
    have zb : Zone τ p s q (.into j) t :=
      zone_congr (.inl sj) (tu.mono fun e => e.symm)
    have tg := h.logic_split ai l aj (fun e => ne (Arm.into.inj e)) eq si zb (by
      filter_upwards [tu, meet] with k e m; rwa [← e] at m)
    have : Ev False := by
      filter_upwards [tg, h.gate_gap ai, ct] with k tg ng ct
      rw [ite_eq_left (show (Arm.into i).gate.Emits from l), ← tg] at ng
      exact ng.ne ct.zero
    exact ev_const.mp this
  · exact .inr ⟨eq, not_not.mp l⟩

section
variable (hi : i ∈ D.c.terms) (hg : g ∈ D.c.emitters) (m : Ev (Duet q s i g t u))
include hi hg m
local notation "Y" => solo q (Arm.into i)
local notation "Z" => solo q (Arm.away g)

lemma zone_in : Zone τ p s q (.into i) t := by
  by_cases ft : Ev (Free τ (.into i) t)
  · left
    refine h.short_in hi ft ?_
    filter_upwards [h.voices, h.term_mem hi, h.emitter hg, m] with k v hi hg m
    exact v.duet_in hi hg m
  · right
    filter_upwards [ev_not.mpr ft, h.voices, h.term_mem hi, h.emitter hg, m,
      h.term_stamp (D.c.into_mem_arms.mpr hi)] with k f v hi hg m e
    obtain ⟨l, a⟩ := v.in_along hi (e ▸ (not_le.mp f).le)
    exact ⟨f, l, a, v.duet_input hi hg m a⟩

lemma duet_faint : ¬Faint s u ((Z).pos s u) := by
  intro f
  apply h.safe_zone (D.c.into_mem_arms.mpr hi) (h.zone_in hi hg m)
  have gap : Ev ((Z).gap s u = (Y).gap s t) := by
    filter_upwards [h.voices, h.term_mem hi, h.emitter hg, m] with k v hi hg m
    exact (v.duet_gap hi hg m).symm
  have red : Ev (s.red u = s.red t) := by
    filter_upwards [h.voices, m] with k v m
    obtain ⟨n, e⟩ := m.echo; rw [e, (v.song n).red]
  have d : Ev (‖(Z).pos s u - (s.red u).1‖ = ‖(Y).pos s t - (s.red t).1‖) := by
    filter_upwards [red, m] with k e m
    rw [e]
    exact congrArg (fun x => ‖x - (s.red t).1‖) m.same.symm
  exact ⟨fun c => f.close (c.congr (.of_forall rfl) (d.mono Eq.symm)),
    fun c => f.tangent (c.congr (d.mono Eq.symm) (gap.mono Eq.symm))⟩

variable (late : Ev (Free τ (.away g) u) →
  ¬(u-bar τ g ≲ 1) → Faint s u ((solo q (.away g)).pos s u))
include late

lemma zone_out : Zone τ p s q (.away g) u := by
  by_cases fu : Ev (Free τ (.away g) u)
  · refine .inl ⟨fu, ?_, by_contra fun c => h.duet_faint hi hg m (late fu c)⟩
    filter_upwards [h.voices, h.emitter hg] with k v hg using v.out_in hg u
  · right
    filter_upwards [ev_not.mpr fu, h.voices, h.term_mem hi, h.emitter hg, m,
      h.term_stamp (D.c.away_mem_arms.mpr hg)] with k f v hi hg m e
    obtain ⟨l, a⟩ := v.out_along hg (e ▸ (not_le.mp f).le)
    exact ⟨f, l, a, v.duet_output hi hg m a⟩

lemma solo_meet {n : Hy ℤ} (e : Ev (u = t + n*s.P)) :
    Ev (i.gate = g ∧ t = q.gateTime g ∧ n = 0) := by
  have zy := h.zone_in hi hg m
  have zz := h.zone_out hi hg m late
  have ay := D.c.into_mem_arms.mpr hi
  have az := D.c.away_mem_arms.mpr hg
  obtain ⟨r, n0, tu⟩ := h.identify ay az zy zz e
  have mt : Ev ((Y).pos s t = (Z).pos s t) := by
    filter_upwards [tu, m] with k e m
    conv_rhs => rw [e]
    exact m.same
  have zz' := zone_congr zz (tu.mono fun e => e.symm)
  suffices Ev (t = G g) by
    filter_upwards [this, h.gate_eq az, n0] with k a b c using ⟨r, a.trans b.symm, c⟩
  have lz : (Arm.away g).gate.Emits := (D.c.mem_emitters.mp hg).2
  rcases zz' with z|z
  · exact h.logic_split az lz ay (by simp) r.symm z zy (mt.mono fun e => e.symm)
  rcases zy with y|y
  · change Ev (t = G (Arm.away g).gate)
    simpa only [r] using h.logic_split ay (r.symm ▸ lz) az (by simp) r y (.inr z) mt
  filter_upwards [z, y, h.gate_free ay, h.gate_free az] with k z y fy fz
  rw [r] at fy
  exact le_antisymm ((not_le.mp y.1).le.trans fy) (fz.trans (not_le.mp z.1).le)

end

lemma logic_clean : Ev (∀ i ∈ τ.c.terms, ∀ t, (solo q (.into i)).Cross s t → i.gate.Emits →
    (solo q (.into i)).pos s t ≠ (s.red t).1) := by
  apply h.forall_fin Circuit.terms
  intro i hi
  refine ev_forall.mpr fun t => ev_imp.mpr fun ct => ev_imp.mpr fun l => ev_not.mpr fun e => ?_
  apply h.logic_off (D.c.into_mem_arms.mpr hi) (ev_const.mp l) (h.crossing hi ct)
  have z := e.mono fun x => norm_eq_zero.mpr (sub_eq_zero.mpr x)
  ugrow [z]

lemma rayMarks (src : Ev (q.source = s.red 0)) : Ev (RayMarks τ.c s.P s.i q) := by
  filter_upwards [h.voices, h.post, src] with i v x r
  have hd := v.header
  refine ⟨fun _ => v.trip, ?_, ?_, ?_, fun _ => v.wire_unit, fun _ => v.socket, ?_, ?_⟩
  · rw [r, ← hd.pRay_red 0 0]
    exact (hd.lives_red 0 0).rad_pRay
  · rw [r]
    exact hd.lives_red _ _
  · rw [r, hd.pRay_red]
    simpa using ((chorus hd).red 0)
  · intro a ha b hb e
    rw [Program.event, Program.event, Program.time_arm, Program.time_arm, x a ha, x b hb, e]
  · intro j hj w
    have : ¬(Arm.into j).gate.Emits := fun l => l w
    rw [r, hd.pRay_red, inCord, x _ (τ.c.into_mem_arms.mpr hj), Gates.post, ite_eq_right this]
    rfl

def Target (s : Shell) (q : Program) (g : Gate) : Prop :=
  let t := q.gateTime g
  let e := q.ray (outCord g)
  s.sheet.Approaches s.i t e ∧ s.sheet.label s.i t e ≠ s.src t ∧ s.sheet.label s.i t e ≠ s.sink t

variable [Sheet.LabelAPI]

theorem geo (src : Ev (q.source = s.red 0)) (tar : ∀ g ∈ D.c.emitters, Ev (Target s q g))
    (late : ∀ g ∈ D.c.emitters, ∀ u : Hy ℝ, Ev (Free τ (.away g) u) →
      ¬(u-bar τ g ≲ 1) → Faint s u ((solo q (.away g)).pos s u)) :
    Ev (MarkedGeo τ.c s.P Sector.R s.i s.sheet s.src s.sink q) := by
  have t : Ev (∀ g ∈ τ.c.emitters, Target s q g) := h.forall_fin Circuit.emitters tar
  have d : Ev (∀ i ∈ τ.c.terms, ∀ j ∈ τ.c.terms, ∀ (n : ℤ) (t : ℝ),
      let y := t + n * s.P
      let x := solo q (.into i)
      let z := solo q (.into j)
      x.Cross s t → z.Cross s y → x.pos s t = z.pos s y →
        i = j ∨ (i.gate = j.gate ∧ i.gate.kind = .write)) := by
    apply h.forall_fin Circuit.terms
    intro i hi
    apply h.forall_fin Circuit.terms
    intro j hj
    exact ev_forall.mpr fun n => ev_forall.mpr fun _ =>
      ev_imp.mpr fun ct => ev_imp.mpr fun cu => ev_imp.mpr fun meet =>
        ev_const.mpr (h.different hi hj ct cu (.of_forall rfl) meet)
  have m : Ev (∀ i ∈ τ.c.terms, ∀ g ∈ τ.c.emitters, ∀ (n : ℤ) (t : ℝ),
      Duet q s i g t (t+n*s.P) → i.gate = g ∧ t = q.gateTime g ∧ n = 0) := by
    apply h.forall_fin Circuit.terms
    intro i hi
    apply h.forall_fin Circuit.emitters
    intro g hg
    exact ev_forall.mpr fun n => ev_forall.mpr fun _ => ev_imp.mpr fun m =>
      h.solo_meet hi hg m (late g hg _) (.of_forall rfl)
  filter_upwards [t, d, m, h.voices, h.logic_clean, h.rayMarks src, src]
    with k tar d m v c marks r
  have hd := v.header
  refine ⟨v.score.valid, v.dag, v.isolated, ⟨hd.ns, hd.periodic_src, hd.periodic_sink⟩, r, marks,
    tar, ?_, ?_, fun _ hw _ => v.wire_unique hw, ?_⟩
  · intro i hi
    obtain ⟨t, j⟩ := v.in_cross hi
    exact ⟨t, ⟨j.alive, j.zero⟩, c i hi t j⟩
  · intro i hi j hj n t ct cu
    exact d i hi j hj n t ⟨ct.lives, ct.gap⟩ ⟨cu.lives, cu.gap⟩
  · intro i hi g hg n t ct _ meet
    exact m i hi g hg n t ⟨⟨n, rfl⟩, ct, meet⟩

end Register
end

open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates
open _root_.Set _root_.Filter Cal SmoothBranching.Geometry SmoothBranching.Code SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Hb hiding Phase
open scoped Topology Matrix.Norms.Elementwise
sb_fix_matrix

/-! ## Pole avoidance on the tail -/

lemma follows_apply {E : Type*} [TopologicalSpace E] {f : Hy (ℝ → E)} {q t : Hy ℝ}
    {f₀ : ℝ → E} (h : Sheet.Follows f q f₀) {a} (ht : Time q a t) :
    Near (𝓝 (f₀ a)) (f t) := by simpa using h a (t-q) ht

lemma Time.change {q q' t : Hy ℝ} {a} (h : Time q a t) (e : Ev (q = q')) : Time q' a t :=
  Near.congr h (e.mono fun e => congrArg (_ - ·) e)

variable [SiteCore] {D : Reel} {s : Hy Shell} {r : Hy ℝ} {R : ℝ} {c : Hy Corr}
    {t : Hy ℝ} {x : Hy (V 3)}

lemma Sky.build (base : D.Base) (head : Ev (Header D.φ r s))
    (k : ITracks s c D.s R)
    (p : ∀ q : Hy ℝ, BaseTime D q → PanBase s.i q D.g vault) :
    Sky D r s := by
  refine ⟨base, head, p _, ?_, ?_⟩
  · intro q hq x hx
    obtain ⟨n, e⟩ := ev_exists.mp hq
    refine ((k.seam n).tracks x hx).fst.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually e] with i e
    dsimp only at *
    rw [e]
    rfl
  · intro q t a hq ht
    obtain ⟨n, e⟩ := ev_exists.mp hq
    exact follows_apply (k.seam n).red (ht.change e)

variable [HeaderFace]

lemma Sky.faint (h : Sky D r s) (ha : dist (angle x) (s.src t) ≺ 1)
    (hg : s.sheet.gap (tx t x) ≺ dist (angle x) (s.src t)) :
    Faint s t x := by
  obtain ⟨q, hq, a, ht⟩ := baseTime h.base t
  let y := (D.s.red a).1
  have red : Near (𝓝 y) (s.red t).1 := (h.red hq ht).fst
  have cd : ContDiffAt ℝ 1 angle y := contDiffAt_angle (red_ne h.base.host _)
  have ae : Ev (angle (s.red t).1 = s.src t) := h.header.mono fun hd => red_angle hd _
  simp only [dist_eq_norm] at ha hg
  have nx : Near (𝓝 (angle y)) (angle x) :=
    also ((red.map_nhds cd.continuousAt).congr ae) ha
  have ny : Near (𝓝 (rad y)) (s.sheet.r t (angle x)) := by
    have hi := (h.height hq (a, angle y) (rad_angle y)).near (Near.prodMk ht nx)
    have e : D.s.sheet.r a (angle y) = rad y := by
      have e := red_gap h.base.host a
      rw [Sheet.gap, redEvent, RadGraph.gap_tx] at e
      exact (sub_eq_zero.mp e).symm
    rw [← e]
    refine hi.congr (.of_forall ?_)
    intro
    change s.sheet.r (t-q+q) _ = _
    rw [sub_add_cancel]
  have nr : Near (𝓝 (rad y)) (rad x) := by
    refine also ny ?_
    simp only [Sheet.gap, RadGraph.gap_tx] at hg
    change rad x - s.sheet.r t (angle x) ≺ _ at hg
    ugrow [hg, ha]
  have close : Near (𝓝 y) x := by simpa only [rad_smul_angle] using nr.smul nx
  refine ⟨gap_tiny close red, ?_⟩
  have l := lip cd.tendsCAt close red
  have l' : ‖angle x - s.src t‖ ≲ ‖x - (s.red t).1‖ :=
    l.congr (ae.mono fun e => congrArg (fun y => ‖angle x-y‖) e) (.of_forall rfl)
  ugrow [hg, l']

private lemma back_step {s : Sheet} {g : Met} (h : s.Valid g) (t u : ℝ) (x : V 3) (hx : rad x = 1) :
    s.step g u (s.step g t x u) t = x := by
  have c := (h.lives t x u).p_comp (h.lives t x t)
  rw [h.invariant t x u, pRay_self] at c
  rw [Sheet.step, c]
  change angle (s.phase t x).1 = x
  rw [h.angle_phase, angle_eq hx]

/-- Label avoiding both poles. -/
def OpenLabel (s : Shell) (g : Met) (u : ℝ) (e : Phase) :=
  s.sheet.Approaches g u e ∧
    s.sheet.label g u e ≠ s.src u ∧ s.sheet.label g u e ≠ s.sink u

variable [Sheet.LabelAPI]

lemma OpenLabel.move {s : Shell} {g : Met} {ξ t u : ℝ} {e : Phase}
    (m : s.sheet.Labeling g s.P ξ) (n : s.sheet.NS g 1 s.src s.sink)
    (o : OpenLabel s g t e) (l : Lives g t e u) :
    OpenLabel s g u (pRay g t e u) := by
  have step := back_step m.valid t u _ (m.label_unit o.1)
  refine ⟨o.1.approaches_pRay l, ?_⟩
  rw [m.label_pRay o.1 l, Sheet.labelAt]
  constructor <;> intro hit
  · rw [hit, n.sourcePole.orbit.step] at step
    exact o.2.1 step.symm
  · rw [hit, n.sinkPole.orbit.step] at step
    exact o.2.2 step.symm

variable [Sheet.GentleTransferAPI] [Sheet.BasinAPI]

/-- Launch at an already-safe time. -/
lemma Sky.far {q : Hy ℝ} {a : ℝ} {e : Phase} {z : Hy Shot}
    (h : Sky D r s) (k : ITracks s c D.s R) (hq : BaseTime D q)
    (at' : At z s t q a e) (good : OpenLabel D.s D.g a e)
    (ht : Ev (z.In s t)) (safe : Ev (∀ v ≤ t, z.Safe s v)) :
    Ev (OpenLabel s s.i t (z.atTime s t)) ∧
      ∀ u : Hy ℝ, Near atBot (u-q) → Faint s u (z.pos s u) := by
  obtain ⟨n, eq⟩ := ev_exists.mp hq
  have timing := at'.time.change eq
  have lo := k.cycle.lo
  have pe := at'.unit (ht.mono fun i => i.alive)
  have hx : Ev (rad (z.pos s t) ≤ R) := by
    filter_upwards [h.header, ht] with i hd ht
    have b := ht.vault hd
    simp only [vault, mem_ofPred, Shot.point, sp_tx] at b
    exact (b.trans (by norm_num : (0.110:ℝ) < 0.112)).le.trans lo
  have tail := k.rolls.tail (k.seam n).toArenaWindow timing at'.state hx
    (rad_pos_iff.mp (pe.symm ▸ one_pos))
  have src := follows_apply (k.seam n).src timing
  have sink := follows_apply (k.seam n).sink timing
  constructor
  · have app := (h.header.and safe).mono fun p => Shot.safe_past p.1 p.2
    refine ev_and.mpr ⟨app.mono And.left, ev_and.mpr ⟨ev_not.mpr ?_, ev_not.mpr ?_⟩⟩
    · intro bad
      exact good.2.1 ((tail.label.congr (app.mono fun p => p.2.symm) |>.congr bad).unique src)
    · intro bad
      exact good.2.2 ((tail.label.congr (app.mono fun p => p.2.symm) |>.congr bad).unique sink)
  intro u hu
  have ud : Near atBot (u-t) := by
    simpa only [Near, sub_eq_add_neg, neg_add_rev, neg_neg, ← add_assoc, neg_add_cancel_right] using
      hu.tendsto.atBot_add (at'.time.tendsto.neg)
  have hu' : Near atBot (u - n*D.s.P) := hu.congr (eq.mono fun e => congrArg (_ - ·) e)
  have x : Ev ((ray s.fi t (z.atTime s t) u).1 = z.pos s u) := by
    filter_upwards [h.header, safe, ud.ev (eventually_le_atBot 0)] with i hd safe d
    exact (Shot.fake hd (by
      rw [uIcc_of_ge (sub_nonpos.mp d)]
      exact fun _ w => safe _ w.2)).2
  apply h.faint
  · let p : Hy (V 3) := s.sheet.project s.fi t (z.atTime s t) u
    have r := tail.project u hu'
    have nk : ¬Near (𝓝 0) (dist p (s.sink t)) :=
      fun b => good.2.2 (dist_eq_zero.mp ((r.dist sink).unique b))
    have m := k.backward ud (.of_forall (Sheet.rad_step ..)) nk
    suffices Near (𝓝 0) (dist (angle (z.pos s u)) (s.src u)) by simpa [tiny_real] using this
    refine m.congr ?_
    filter_upwards [h.header, x] with i hd x
    rw [← x]
    exact congrArg (dist · _) (back_step hd.front.setting_f.valid _ _ _ (rad_angle _))
  · rintro ⟨C, hC, b⟩
    have rad : Ev (rad (s.src t) = 1) := h.header.mono fun hd => hd.ns.sourcePole.orbit.rad _
    have m := tail.angular u hu' rad src good.2.1.symm C⁻¹ (inv_pos.mpr hC)
    obtain ⟨i, d, l, e, hd⟩ := (b.and (m.and (x.and h.header))).exists
    rw [e, hd.ns_f.sourcePole.orbit.step] at l
    exact l.not_ge ((inv_mul_le_iff₀ hC).mpr ((le_abs_self _).trans d))

namespace Register

variable [EndAPI] [Lor.PathCalc] [Sheet.ArenaAPI] {τ : Hy Tune} {p : Hy Player}
    {B : Hy Settle} {q : Hy Program}
    (h : Register D τ p s B q) (k : ITracks s c D.s R)
include h k

lemma tail {g} (hg : g ∈ D.c.emitters) :
    Ev (Target s q g) ∧ ∀ u : Hy ℝ, Near atBot (u-bar τ g) →
      Faint s u ((solo q (.away g)).pos s u) := by
  let a := Arm.away g
  let z : Hy Shot := solo q a
  have ha := D.c.away_mem_arms.mpr hg
  have la : a.gate.Emits := (D.c.mem_emitters.mp hg).2
  obtain ⟨C, hC, l⟩ := h.limit
  let b := -(C+1)
  let t : Hy ℝ := b + bar τ g
  have ti : Ev (z.In s t) := by
    filter_upwards [h.voices, h.emitter hg] with i v hg using v.out_in hg t
  have e : Ev (τ.gateTime D.w a.gate - t = C+1) := .of_forall (by
    intro
    rw [gateTime, Reel.time, ite_eq_left la]
    change 0 + bar τ g - (-(C+1)+bar τ g) = C+1
    ring)
  have lt : Ev (t ≤ τ.gateTime D.w a.gate) := e.mono fun e => sub_nonneg.mp (e ▸ by positivity)
  have free := h.gate_free ha
  have safe : Ev (∀ u ≤ t, z.Safe s u) := by
    filter_upwards [h.voices, h.emitter hg, e, lt, l, free, h.term_stamp ha] with i v hg e lt l f ht u le
    refine ⟨(v.out_in hg u).hall v.header, fun n => ?_⟩
    have m := l n (v.out_in hg _) (le.trans lt) (v.out_clear hg (by rwa [ht]) (le.trans lt))
    linarith only [le, m, e]
  have sw := h.sweep ha ((lt.and free).mono fun p => p.1.trans p.2) ti
  have ba := h.base a.gate
  have aim := h.logic_at ha la
  have timing : Time (bar τ g) b t := Time.center ..
  have good : OpenLabel D.s D.g 0 (0, dir (D.mom a)) := by
    refine ⟨h.reel.host.arena_f.approaches _
      (by norm_num [Sector.R]) (h.oblique ha la).1.1, ?_⟩
    exact (h.reel.oblique ha la).incoming h.reel.host (z := 0)
      (by simpa using h.reel.host.farm.rho_pos.le)
  obtain ⟨open', faint⟩ := h.sky.far k ba (sw.follow h.sky ba aim timing)
    (good.move h.reel.host.arena_f.labeling h.reel.host.ns_f (sw.through h.sky ba aim timing).lives)
    ti safe
  refine ⟨?_, faint⟩
  filter_upwards [h.voices, h.arm ha, ti, open'] with i v ha ti o
  have step := ti.alive.from_iff.mpr ti.alive.init
  have m := o.move (v.header.setting.labeling v.header.gentle) v.header.ns step
  rw [ti.alive.at_pRay ti.alive.init, Shot.init] at m
  change OpenLabel s s.i (q.gateTime g) (normed (q.ray (.arm a))) at m
  rw [v.normed_wire (τ.c.arm_mem_cords.mpr ha)] at m
  exact m

/-- Strong Hb geometry. -/
theorem marked (src : Ev (q.source = s.red 0)) :
    Ev (MarkedGeo τ.c s.P Sector.R s.i s.sheet s.src s.sink q) := by
  refine h.geo src (fun _ hg => (h.tail k hg).1) ?_
  intro g hg u f unbounded
  apply (h.tail k hg).2
  have e : Near (𝓝 (0:ℝ)) (τ.termTime (.away g)-bar τ g) := h.term _
  apply tendsto_atBot.mpr
  intro x
  change Ev (u - bar τ g ≤ x)
  by_contra ne
  apply unbounded
  have b : Ev (|u - bar τ g| ≤ |x| + 1) := by
    filter_upwards [f, e.ev (eventually_le_nhds zero_lt_one), ev_not.mpr ne] with i f e n
    rw [Free] at f
    exact abs_le.mpr ⟨by linarith only [n, neg_le_abs x],
      by linarith only [f, e, abs_nonneg x]⟩
  ugrow [b]

end Register

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates
