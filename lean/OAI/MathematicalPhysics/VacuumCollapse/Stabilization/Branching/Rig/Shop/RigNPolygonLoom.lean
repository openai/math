module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop.RigNPolygonPenumbra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

/-!
# Weaving the row skeleton

We place provisional cavity events using our loop construction. Each cycle
gets an anchor in a small parabolic palette; the cords interpolate between
anchors (zero color at a gate end). The limiting planes of travel have
slope given by the palette secant or tangent. This gives the nominal geometry
for the scaffold; we include the trunk gap estimate.

The step directions bend at each vertex. Cycles use the alternating bends;
the path endpoint heading is biased by one tooth at a fork and half a tooth
at the gate end.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

def hue (c : Circuit) (j : Node) : ℝ :=
  (20 + c.nodes.toList.idxOf j : ℝ)⁻¹

lemma hue_pos c j : 0 < hue c j := by unfold hue; positivity

lemma hue_le c j : hue c j ≤ 0.05 := by
  unfold hue
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num

lemma hue_inj {c j k} (h : j ∈ c.nodes) (e : hue c j = hue c k) : j = k := by
  apply (List.idxOf_inj (Finset.mem_toList.mpr h)).mp
  exact_mod_cast add_left_cancel (inv_injective e)

lemma poised_axis : Poised axis :=
  ⟨by simp [axis], by norm_num [axis], by change |(0 : ℝ)| ≤ _; norm_num⟩

section
variable [Stock]

section
variable [UIdx]

def home (j : Node) : Dye :=
  let a := hue s.c j
  ⟨a, 0, s.ρ • prism a, axis⟩

def tiptoe (j : Node) (i : ℤ) (r : ℝ) : Dye :=
  { home j with x := nudge ((home j).mark i) axis r }

def bendSide (x : Socket) : ℝ :=
  if x.side = .unstable then 1 else -1

def branch (x : Socket) (d : ℤ) :=
  tiptoe (x.bridge s.c) (s.switch x d) (bendSide x)

def border (d : ℤ) : Cord → Dye × Dye
  | .arm (.away g) =>
      ((Plug.mk (.away g) d).dye, branch (.arm (.away g)) d)
  | .arm (.into k) =>
      (branch (.arm (.into k)) d, (Plug.mk (.into k) d).dye)
  | .link e =>
      (branch (.link e .unstable) d, branch (.link e .stable) d)

def weave : Row → Thread
  | .cy j => ⟨none, home j, home j⟩
  | .path p d => ⟨some (s.lo p d), (border d p).1, (border d p).2⟩

def warp (t : Tick) := (weave t.row).node t.i
def amp (t : Tick) := (weave t.row).amp t.i
def course (t : Tick) := (weave t.row).head t.i
def head (t : Tick) := course (s.place t)

@[simp] lemma head_place t : head (s.place t) = head t := by simp [head]

/-- Course heading bias -/
def offset (t : Tick) : ℝ := (s.socket t).elim 0 bendSide

@[simp] lemma tiptoe_zero (j i) : tiptoe j i 0 = home j := by
  simp [tiptoe, nudge]; rfl

omit [Stock] [UIdx] in
lemma bendSide_abs x : |bendSide x| = 1 := by
  unfold bendSide; split <;> norm_num

lemma border_low {x : Socket} (hx : x.side = .unstable) (d) :
    (border d x.cord).1 = branch x d := by
  rcases x with ⟨_ | _⟩ | ⟨_, _ | _⟩ <;> first | contradiction | rfl

lemma border_high {x : Socket} (hx : x.side = .stable) (d) :
    (border d x.cord).2 = branch x d := by
  rcases x with ⟨_ | _⟩ | ⟨_, _ | _⟩ <;> first | contradiction | rfl

lemma warp_cy (j) {i} (hi : block ∣ i) :
    warp ⟨.cy j, i⟩ = (home j).mark i ∧ course ⟨.cy j, i⟩ = axis :=
  (weave (.cy j)).meet_left hi rfl

lemma warp_zero j : warp ⟨.cy j, 0⟩ 0 = 0 := by
  rw [(warp_cy j (dvd_zero _)).1]
  simp [Dye.mark, Tune.tap, home]

lemma nudge_zero z w : nudge z w 0 = w := by simp [nudge]

namespace SetUp

variable (g : SetUp)
include g

lemma div_lo p d : block ∣ s.lo p d := by
  have h : block ∣ s.center p.bar d := dvd_mul_of_dvd_right g.div _
  unfold Score.lo; split
  · exact h
  · exact dvd_sub h g.div

lemma div_hi p d : block ∣ s.hi p d :=
  dvd_add (g.div_lo ..) g.div

lemma div_switch x d : block ∣ s.switch x d := by
  unfold Score.switch; split
  · exact g.div_lo ..
  · exact g.div_hi ..

lemma meet_lo p d :
    warp ⟨.path p d, s.lo p d⟩ = (border d p).1.mark (s.lo p d) ∧
    course ⟨.path p d, s.lo p d⟩ = (border d p).1.x :=
  (weave (.path p d)).meet_left (g.div_lo p d) ((weave (.path p d)).fraction_left rfl)

lemma meet_hi p d :
    warp ⟨.path p d, s.hi p d⟩ = (border d p).2.mark (s.hi p d) ∧
    course ⟨.path p d, s.hi p d⟩ = (border d p).2.x :=
  (weave (.path p d)).meet_right (g.div_hi p d) ((weave (.path p d)).fraction_right g rfl)

lemma meet_ap x d :
    warp (s.aperture x d) = (branch x d).mark (s.switch x d) ∧
    course (s.aperture x d) = (branch x d).x := by
  unfold Score.aperture
  cases e : x.side
  case unstable =>
    rw [Score.switch_lo _ e, ←border_low e]
    exact g.meet_lo ..
  case stable =>
    rw [Score.switch_hi _ e, ←border_high e]
    exact g.meet_hi ..

lemma winding t :
    warp (s.place t) = warp t ∧ course t = nudge (warp t) (head t) (offset t) := by
  unfold offset head
  cases e : s.socket t with
  | none =>
    rw [Score.place_of_socket_none e]
    exact ⟨rfl, (nudge_zero _ _).symm⟩
  | some x =>
    obtain ⟨d, rfl⟩ := s.toScore.socket_eq_some e
    rw [g.score.place_aperture, (g.meet_ap ..).1, (g.meet_ap ..).2]
    unfold Score.fork
    obtain ⟨u, v⟩ := warp_cy (x.bridge s.c) (g.div_switch x d)
    rw [u, v]
    exact ⟨rfl, rfl⟩

lemma warp_place t : warp (s.place t) = warp t := (g.winding t).1

lemma meets_tip (p : Plug) :
    warp p.tip = p.stop 0 ∧ course p.tip = p.dye.x := by
  rw [←p.dye_mark g]
  rcases p with ⟨_ | _, d⟩
  · simp only [Plug.tip, Score.terminal_into]
    exact g.meet_hi _ d
  · exact g.meet_lo _ d

end SetUp
end

/-! ## Echo -/

section
variable [UIdx]

namespace SetUp

variable (g : SetUp)
include g

lemma mark_add (a : Dye) (i k) :
    a.mark (i + k * s.N) = post (k * s.P) (a.mark i) := by
  rw [Dye.mark, Dye.mark, tap_add, g.tap_shift, post_tx, add_right_comm]

variable [SiteCore] [Deal]

lemma branch_add x d k : branch x (d + k) = branch x d := by
  unfold branch tiptoe
  rw [Score.switch_add, g.mark_add, nudge_post g]

lemma dye_add a d k : (Plug.mk a (d + k)).dye = (Plug.mk a d).dye :=
  (Plug.mk a d).dye_shift g k

lemma border_add p d k : border (d + k) p = border d p := by
  rcases p with ⟨_ | _⟩ | _
  all_goals simp [border, g.dye_add, g.branch_add]

lemma weave_shift (r : Row) k : weave (r.shift k) = (weave r).echo (k * s.N) := by
  cases r
  · rfl
  · simp [weave, Score.lo_add, g.border_add, Thread.echo]

lemma warps t d :
    warp (s.shift d t) = post (d * s.P) (warp t) ∧
    course (s.shift d t) = course t ∧ amp (s.shift d t) = amp t := by
  unfold warp course amp
  rw [Score.shift_row, Score.shift_i, g.weave_shift, ←g.tap_shift]
  refine Thread.repeats _ g (dvd_mul_of_dvd_right g.period_blocks _) ?_ _
  rw [g.tap_shift, zeroKey.echo g]

lemma warp_echo t d : warp (s.shift d t) = post (d * s.P) (warp t) :=
  (g.warps t d).1

lemma head_echo t d : head (s.shift d t) = head t := by
  rw [head, Score.place_shift]
  exact (g.warps _ d).2.1

end SetUp
end

/-! ## Palette -/

section
variable [UIdx]

def Tint (r : Row) (a : ℝ) :=
  (a = 0 ∧ ¬r.Trunk) ∨ ∃ j ∈ s.c.nodes, Gates.Support s.c r j ∧ a = hue s.c j

def Lacquer (r : Row) (d : Dye) :=
  (∃ p : Plug, p.Valid ∧ ¬r.Trunk ∧ d = p.dye) ∨
  (∃ j i c, j ∈ s.c.nodes ∧ Gates.Support s.c r j ∧ |c| ≤ 1 ∧ d = tiptoe j i c)

lemma Tint.pos {r a} (h : Tint r a) (t : r.Trunk) : 0 < a := by
  rcases h with g|⟨_, _, _, rfl⟩
  · exact (g.2 t).elim
  · exact hue_pos ..

lemma Tint.ne {t k : Tick} {a b} (h : Tint t.row a) (g : Tint k.row b)
    (u : t.row.Trunk) (d : Drum.Unrelated s t k) : a ≠ b := by
  intro e
  rcases h with v|⟨j, jm, js, rfl⟩
  · exact v.2 u
  rcases g with ⟨rfl, -⟩|⟨l, -, ls, rfl⟩
  · exact (hue_pos ..).ne' e
  · cases hue_inj jm e; exact d _ js ls

lemma Lacquer.tint {r d} (h : Lacquer r d) : Tint r d.tint := by
  rcases h with ⟨_, _, f, rfl⟩ | ⟨_, _, _, m, u, _, rfl⟩
  · exact .inl ⟨rfl, f⟩
  · exact .inr ⟨_, m, u, rfl⟩

namespace SetUp

variable (g : SetUp)
include g

lemma branch_lacquer (x : Socket) {d} (h : x.cord ∈ s.c.cords) :
    Lacquer (.path x.cord d) (branch x d) := by
  refine .inr ⟨_, _, _, g.valid.socket_bridge (s.c.mem_sockets.mpr h), ?_, (bendSide_abs x).le, rfl⟩
  rcases x with ⟨_ | _⟩ | ⟨_, _ | _⟩
  all_goals first | exact .inl rfl | exact .inr rfl

lemma glazes {t : Tick} (h : s.Corner t) :
    Lacquer t.row (weave t.row).left ∧ Lacquer t.row (weave t.row).right := by
  rcases t with ⟨(_|⟨p, d⟩), i⟩
  · apply and_self_iff.mpr
    exact .inr ⟨_, 0, 0, h, .inl rfl, by norm_num, (tiptoe_zero _ _).symm⟩
  rcases p with ⟨_ | _⟩ | ⟨e⟩
  · exact ⟨g.branch_lacquer (.arm (.into _)) h.1,
           .inl ⟨⟨_, d⟩, s.c.arm_mem_cords.mp h.1, id, rfl⟩⟩
  · exact ⟨.inl ⟨⟨_, d⟩, s.c.arm_mem_cords.mp h.1, id, rfl⟩,
           g.branch_lacquer (.arm (.away _)) h.1⟩
  · exact ⟨g.branch_lacquer (.link e .unstable) h.1,
           g.branch_lacquer (.link e .stable) h.1⟩

/-- If at least one of two unrelated, contemporaneous rows is a trunk,
at least one is cyclic. -/
lemma one_cycle {t k} (h : s.Post t) (j : s.Post k)
    (u : t.row.Trunk) (d : Drum.Unrelated s t k)
    (w : |t.i - k.i| ≤ s.n) : t.row.Cycle ∨ k.row.Cycle := by
  rcases t with ⟨(_ | ⟨(_|_), _⟩), _⟩
  · exact .inl trivial
  · exact False.elim u
  rcases k with ⟨(_ | ⟨(_|_), _⟩), _⟩
  · exact .inr trivial
  · cases (g.score.post_spacing h j w).1
  · cases (g.score.post_spacing h j w).1
    exact (d _ (.inl rfl) (.inl rfl)).elim

end SetUp
end

omit [Stock] in
lemma fin_standard {α : Type} (s : Finset α) {x : Hy α} (h : Ev (x ∈ s)) :
    ∃ j, Ev (x = j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [ev_const] at h
  | insert i s _ ih =>
    simp only [Finset.mem_insert, ev_or] at h
    exact h.elim (fun e => ⟨_, e⟩) ih

lemma Lasting.congr {d d' : Hy Dye} {a} (h : Lasting d a) (e : Ev (d = d')) : Lasting d' a := by
  obtain ⟨x, hx, s⟩ := h.x
  have k : Ev (d.early = d'.early) := e.mono fun w => by rw [w]
  refine ⟨h.tint.congr ?_, h.low, h.z.congr ?_, by ugrow [k, h.early], x, hx.congr ?_, s⟩
  all_goals exact e.mono fun w => by rw [w]

/-! ## Lifting labels -/

def Peg (t : Hy Tick) := Ev (s.Post t)
def Mark (t : Hy Tick) := Ev (s.Corner t)
def Star (t : Hy Tick) := Ev (s.Spot t)
def Play (t : Hy Tick) := Ev (s.Leg t)
def Skip (t : Hy Tick) := Ev (s.Step t)

variable {t k : Hy Tick}

lemma Peg.ev (h : Peg t) : Ev (s.Post t) := h

lemma Peg.congr (h : Peg t) (e : Ev (t = k)) : Peg k :=
  (h.ev.and e).mono fun w => by beta_reduce; rw [← w.2]; exact w.1
lemma Peg.echo (h : Peg t) (d : Hy ℤ) : Peg (s.shift d t) :=
  h.ev.mono fun v => by simpa only [Score.post_shift]

lemma Mark.ev (h : Mark t) : Ev (s.Corner t) := h

lemma Mark.congr (h : Mark t) (e : Ev (t = k)) : Mark k :=
  (h.ev.and e).mono fun w => by beta_reduce; rw [← w.2]; exact w.1
lemma Mark.echo (h : Mark t) (d : Hy ℤ) : Mark (s.shift d t) :=
  h.ev.mono fun v => by simpa only [Score.corner_shift]

lemma Star.ev (h : Star t) : Ev (s.Spot t) := h

lemma Star.congr (h : Star t) (e : Ev (t = k)) : Star k :=
  (h.ev.and e).mono fun w => by beta_reduce; rw [← w.2]; exact w.1
lemma Star.echo (h : Star t) (d : Hy ℤ) : Star (s.shift d t) :=
  h.ev.mono fun v => by simpa only [Score.spot_shift]

lemma Play.ev (h : Play t) : Ev (s.Leg t) := h

lemma Play.congr (h : Play t) (e : Ev (t = k)) : Play k :=
  (h.ev.and e).mono fun w => by beta_reduce; rw [← w.2]; exact w.1
lemma Play.echo (h : Play t) (d : Hy ℤ) : Play (s.shift d t) :=
  h.ev.mono fun v => by simpa only [Score.leg_shift]

lemma Skip.ev (h : Skip t) : Ev (s.Step t) := h

lemma Skip.congr (h : Skip t) (e : Ev (t = k)) : Skip k :=
  (h.ev.and e).mono fun w => by beta_reduce; rw [← w.2]; exact w.1
lemma Skip.echo (h : Skip t) (d : Hy ℤ) : Skip (s.shift d t) :=
  h.ev.mono fun v => by simpa only [Score.step_shift]

lemma Mark.peg (h : Mark t) : Peg t := h.ev.mono (·.post)
lemma Star.mark (h : Star t) : Mark t := h.ev.mono (·.corner)
lemma Star.fixed (h : Star t) : Ev (s.place t = t) := h.ev.mono (·.fixed)
lemma Skip.play (h : Skip t) : Play t := h.ev.mono (·.leg)

lemma Play.start (h : Play t) : Peg t := h.ev.mono (·.start)
lemma Play.finish (h : Play t) : Peg t.succ := h.ev.mono (·.finish)
lemma Skip.start (h : Skip t) : Mark t := h.ev.mono (·.start)
lemma Skip.finish (h : Skip t) : Mark t.succ := h.ev.mono (·.finish)

lemma Peg.cases (h : Peg t) :
    Mark t ∨ ∃ p, Fits p ∧ Ev (t = p.gatePost) := by
  have g : Ev (s.Corner t ∨ ∃ p : Plug, p.Valid ∧ t = p.gatePost) := h.ev.mono fun w =>
    w.cases.imp id (by rintro ⟨a, ha, d, e⟩; exact ⟨⟨a, d⟩, ha, e⟩)
  simp only [ev_or, ev_exists, ev_and] at g
  exact g

lemma Play.cases (h : Play t) :
    Skip t ∨ ∃ p, Fits p ∧ Ev (t = p.leg) := by
  have g : Ev (s.Step t ∨ ∃ p : Plug, p.Valid ∧ t = p.leg) := h.ev.mono fun w =>
    w.cases.imp id (by rintro ⟨a, ha, d, e⟩; exact ⟨⟨a, d⟩, ha, e⟩)
  simp only [ev_or, ev_exists, ev_and] at g
  exact g

variable [SiteCore] [Deal]

lemma Mark.star (h : Mark t) : Star (s.place t) :=
  (score.and h.ev).mono fun w => w.1.place_spot w.2

namespace Fits

variable {p : Hy Plug} (h : Fits p)
include h

lemma gate : Peg p.gatePost :=
  (score.and h.valid).mono fun w => w.1.gate_post w.2 _

lemma leg : Play p.leg :=
  (score.and h.valid).mono fun w => w.1.armLeg_leg w.2 _

lemma tip : Star p.tip :=
  (score.and h.valid).mono fun w => w.1.terminal_spot w.2 _

end Fits

/-! ## Loom estimates -/

lemma lasting_cy {j : Hy Node} {i : Hy ℤ} {c : Hy ℝ}
    (h : Ev (j ∈ s.c.nodes)) (hc : Ev (|c| ≤ 1)) :
    ∃ a, Ev (hue s.c j = a) ∧ Lasting (tiptoe j i c) a := by
  obtain ⟨q, hq⟩ := std_zero_iff.mp (tune.plan.map ScorePlan.c)
  obtain ⟨v, hv⟩ := fin_standard q.nodes (x := j) (by
    filter_upwards [h, hq] with _ h hq; rwa [← hq])
  have e : Ev (hue s.c j = hue q v) := by
    filter_upwards [hv, hq] with _ hv hq; rw [hv, hq]
  have hz : dyed (home j).z ↝ₛ prism (hue q v) := by
    apply (Near.const _).congr
    filter_upwards [ready, e] with _ g e
    change _ = s.ρ⁻¹ • s.ρ • prism (hue s.c j)
    rw [inv_smul_smul₀ g.ρ_pos.ne', e]
  have ce : Central ((home j).mark i) := by
    apply (near0.mpr (show ‖(home j).z‖ ≺ 1 from by drum [dyed_size hz.shB])).congr
    exact .of_forall (sp_tx ..).symm
  obtain ⟨t, ht⟩ := ce.here
  obtain ⟨_, d⟩ := near_num (x := c) (by ugrow [hc])
  have a := Near.const axis
  refine ⟨_, e, (Near.const _).congr (e.mono Eq.symm), ⟨(hue_pos ..).le, hue_le ..⟩, hz, ?_, axis, ?_, poised_axis⟩
  · change 0 ≲ s.e; ugrow []
  · exact (Feather.nudged ht a (poised_axis.flat (m := 0) (by norm_num)).wide d).near a

lemma lasts {r : Hy Row} {d : Hy Dye} (h : Ev (Lacquer r d)) :
    ∃ a, Lasting d a ∧ Ev (d.tint = a) := by
  simp only [Lacquer, ev_or, ev_exists, ev_and] at h
  rcases h with ⟨p, h, -, e⟩ | ⟨j, i, c, h, -, hc, e⟩
  · exact ⟨0, (Fits.lasting h).congr (e.mono Eq.symm), e.mono (congrArg Dye.tint)⟩
  · obtain ⟨a, ha, g⟩ := lasting_cy (i := i) h hc
    exact ⟨a, g.congr (e.mono Eq.symm),
      (e.and ha).mono fun w => (congrArg Dye.tint w.1).trans w.2⟩

structure Tapestry (r : Hy Row) (a b : ℝ) : Prop extends Woven (weave r) a b where
  one : Ev (Tint r a)
  two : Ev (Tint r b)
  single : Ev (r.Cycle → a = b)

omit [SiteCore] [Deal] in
lemma thread_cycle [UIdx] {r : Row} (h : r.Cycle) :
    (weave r).left = (weave r).right := by cases r <;> [rfl; contradiction]

omit [SiteCore] [Deal] in
lemma offset_size (t : Hy Tick) : Ev (|offset t| ≤ 1) := by
  apply Ev.of_forall; intro
  unfold offset; cases s.socket t <;> simp [bendSide_abs]

namespace Mark

variable (h : Mark t)
include h

lemma tapestry : ∃ a b, Tapestry t.row a b := by
  have u := (ready.and h.ev).mono fun w => w.1.glazes w.2
  obtain ⟨a, l, hl⟩ := lasts u.left
  obtain ⟨b, r, hr⟩ := lasts u.right
  refine ⟨a, b, ⟨l, r⟩, ?_, ?_, ?_⟩
  · filter_upwards [u, hl] with _ u e
    rw [← e]; exact u.1.tint
  · filter_upwards [u, hr] with _ u e
    rw [← e]; exact u.2.tint
  · filter_upwards [hl, hr] with _ l r c; rw [← l, ← r, thread_cycle c]

lemma stamp : warp t 0 ≋[s.e] s.tap t.i := by
  obtain ⟨_, _, w⟩ := h.tapestry
  exact Close.real.mpr (w.stamp _)

lemma color : ‖sp (warp t)‖ ≲ s.ρ := by
  obtain ⟨_, _, w⟩ := h.tapestry
  obtain ⟨_, -, m⟩ := w.tone t.i
  exact dyed_size m.shB

lemma center : Central (warp t) :=
  near0.mpr (by drum [h.color])

lemma heading : ∃ v, head t ↝ₛ v ∧ Wide v ∧ |dir v 2| ≤ 0.6 := by
  obtain ⟨_, _, w⟩ := h.star.mark.tapestry
  obtain ⟨v, l, f⟩ := w.head (s.place t).i
  exact ⟨v, l, f.wide, f.pitch⟩

lemma bias : Feather (warp t) (course t) (head t) (offset t) := by
  obtain ⟨_, hu⟩ := h.center.here
  obtain ⟨_, hv, r, -⟩ := h.heading
  obtain ⟨_, d⟩ := near_num (x := offset t) (by ugrow [offset_size t])
  exact (Feather.nudged hu hv r d).congr
    (ready.mono fun g => ⟨rfl, (g.winding t).2.symm, rfl, rfl⟩)

lemma tap : Tap (warp t) (warp t.succ) (amp t) := by
  obtain ⟨_, _, w⟩ := h.tapestry
  exact w.tap t.i

end Mark

def wheel [UIdx] (t : Tick) := flipcar (warp t) (warp t.succ) (amp t)

/-- Lateral bend of a leg at a tip. This formula works also
at a terminal (using evenness of the tip timestamp). -/
def skew [UIdx] (t : Tick) (h : Half) := parity t.i / 2 + offset (t.tip h)

namespace Skip

variable (h : Skip t)
include h

lemma tap : Tap (warp t) (warp t.succ) (amp t) := h.start.tap

lemma feather :
    Feather (warp t) (wheel t) (head t) (skew t .future) ∧
    Feather (warp t.succ) (wheel t) (head t.succ) (skew t .past) := by
  obtain ⟨_, _, w⟩ := h.start.tapestry
  obtain ⟨l, r⟩ := w.feather t.i
  exact ⟨l.trans h.start.bias, r.trans h.finish.bias⟩

end Skip

/-! ## Trunk gap

Geometry estimates are given for any choice of points staying sufficiently
close to warp positions. We use this flexibility below (small perturbations
for clearance and shooting).
-/

section
open scoped SmoothBranching.RealArith
omit [Stock] [SiteCore] [Deal]

/-- Two chordal positions don't line up in the travel plane.
Here at least one chord is a point (plane slope then uses tangency). -/
lemma Flat.separate {c d : ℝ} {v} (f : Flat (c + d) v)
    {a b t} (ht : t ∈ Icc 0 1) (point : a = b ∨ c = d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (u r : ℝ) :
    blend t (prism a) (prism b) - blend u (prism c) (prism d) - r • v ≠ 0 := by
  intro e
  obtain ⟨k, -, vk⟩ := f.plane
  have w := congrArg (fun v : V 3 => v 2 - (c + d) * v 1 - k * v 0) e
  simp [blend, prism, vk] at w
  have h : (1 - t) * (a - c) * (a - d) + t * (b - c) * (b - d) = 0 := by
    rarith [w]
  rcases point with rfl|rfl
  · have z := mul_ne_zero (sub_ne_zero.mpr ac) (sub_ne_zero.mpr ad)
    apply z; rarith [h]
  · have i := sq_pos_of_ne_zero (sub_ne_zero.mpr ac)
    have j := sq_pos_of_ne_zero (sub_ne_zero.mpr bc)
    rcases ht.1.eq_or_lt with e|p
    · subst t; rarith [h, i]
    · have l := sub_nonneg.mpr ht.2
      rarith [h, l * i, p * j]

lemma prism_mix {a b t} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    blend t (prism a) (prism b) ≠ 0 := by
  intro e
  have w := congrArg (· 1) e
  simp [blend, prism] at w
  rcases ht.1.eq_or_lt with rfl|p
  · rarith [w, ha]
  · have l := sub_nonneg.mpr ht.2
    rarith [w, l * ha, p * hb]

end

omit [SiteCore] [Deal] in
lemma dyed_lower {z : Hy (V 3)} {v} (h : dyed z ↝ₛ v) (hv : v ≠ 0) :
    s.ρ ≲ ‖z‖ := by
  have w := h.shS hv
  simp only [dyed, norm_smul, Real.norm_eq_abs] at w
  ugrow [w]

structure Inset (t : Hy Tick) (z : Hy (V 4)) : Prop where
  mark : Mark t
  close : z ≋[s.d] warp t

namespace Inset

variable {z y : Hy (V 4)} (p : Inset t z)
include p

lemma stamp : z 0 ≋[s.e] s.tap t.i :=
  ((p.close.compV 0).mono (by drum [])).trans p.mark.stamp

lemma bar : z 0 ≋[1] s.tap t.i := p.stamp.mono (by drum [])

lemma color : ‖sp z‖ ≲ s.ρ := by
  exact Close.at_zero.mp ((p.close.spV.mono (by drum [])).trans (Close.at_zero.mpr p.mark.color))

lemma center : Central z := near0.mpr (by drum [p.color])

lemma sync (q : Inset k y) (u : z 0 ≋[1] y 0) :
    Ev (|t.i - k.i| ≤ s.n) := coeval ((p.bar.symm.trans u).trans q.bar)

lemma drift (q : Inset k y) (e : Ev (t.row = k.row)) :
    sp z ≋[s.d + s.ρ * |z 0 - y 0|] sp y := by
  obtain ⟨_, _, w⟩ := p.mark.tapestry
  have l := ((w.knot t.i).trans p.close.symm).spV
  have r : (weave t.row).node k.i ≋[s.d] warp k :=
    .of_eq (e.mono fun e => by rw [e]; rfl)
  have r := (((w.knot k.i).trans r).trans q.close.symm).spV
  have h : (t.i - k.i : ℝ) / s.n ≲ s.e + |z 0 - y 0| := by
    have h : s.tap t.i ≋[s.e + |z 0 - y 0|] s.tap k.i :=
      (p.stamp.symm.mono (by drum [])).trans
        ((Close.real.mpr (by drum []) : z 0 ≋[s.e + |z 0 - y 0|] y 0).trans (q.stamp.mono (by drum [])))
    drum [tap_gap t.i k.i, h.val]
  refine ((l.symm.mono ?_).trans ((w.spatial _ _).mono ?_)).trans (r.mono ?_)
  all_goals drum [h]

lemma tone {a b} (w : Tapestry t.row a b) :
    ∃ u ∈ Icc 0 1, dyed (sp z) ↝ₛ blend u (prism a) (prism b) := by
  obtain ⟨u, v, m⟩ := w.tone t.i
  exact ⟨u, v, dyed_echo m p.close.symm.spV⟩

lemma trunk (h : Ev t.row.Trunk) : s.ρ ≲ ‖sp z‖ := by
  obtain ⟨_, _, w⟩ := p.mark.tapestry
  obtain ⟨_, v, m⟩ := p.tone w
  apply dyed_lower m
  exact prism_mix (ev_const.mp ((w.one.and h).mono fun l => l.1.pos l.2))
    (ev_const.mp ((w.two.and h).mono fun l => l.1.pos l.2)) v

lemma gap (q : Inset k y) (trunk : Ev t.row.Trunk) (d : Ev (Drum.Unrelated s t k))
    (tick : z 0 - y 0 ≲ s.ρ)
    {velocity : Hy (V 3)} {v : V 3} {r : ℝ}
    (kh : head k ↝ₛ v) (kn : velocity ↝ₛ r • v) :
    s.ρ ≲ ‖sp z - sp y - (z 0 - y 0) • velocity‖ := by
  obtain ⟨a, b, g⟩ := p.mark.tapestry
  obtain ⟨c, e, f⟩ := q.mark.tapestry
  obtain ⟨_, ht, hx⟩ := p.tone g
  obtain ⟨_, -, hy⟩ := q.tone f
  obtain ⟨_, n⟩ := near_num (x := s.ρ⁻¹ * (z 0 - y 0)) (by drum [tick])
  have s1 : a = b ∨ c = e := by
    have m := p.sync q (Close.real.mpr (by drum [tick]))
    apply ev_const.mp
    filter_upwards [ready, p.mark.peg.ev, q.mark.peg.ev, trunk, d, m, g.single, f.single]
      with _ g u v tr d m x y using (g.one_cycle u v tr d m).imp x y
  have diff {a b} (h : Ev (Tint t.row a)) (j : Ev (Tint k.row b)) : a ≠ b := by
    apply ev_const.mp
    filter_upwards [h, j, trunk, d] with _ i j u d using i.ne j u d
  obtain ⟨v', h', flat⟩ := f.head k.i
  have eq := h'.unique (q.mark.bias.near kh)
  subst v'
  have u := (hx.sub hy).sub (n.smul kn)
  rw [smul_smul _ r] at u
  apply dyed_lower (u.congr ?_)
  · exact flat.separate ht s1 (diff g.one f.one) (diff g.one f.two) (diff g.two f.one) _ _
  · exact .of_forall (by intro; rw [dyed, dyed, dyed, smul_sub, smul_sub, smul_smul])

end Inset

lemma warp_place (t : Hy Tick) : Ev (warp (s.place t) = warp t) :=
  ready.mono fun h => h.warp_place _

omit [SiteCore] [Deal] in
lemma Mark.inset (h : Mark t) : Inset t (warp t) := ⟨h, .rfl⟩

/-! ## Incident legs

At each spot there are two primary incidences (one of each side).
There is at most one extra incidence, and only at a fork.
-/

end

@[ext]
structure Nib where
  leg : Tick
  h : Half
  deriving DecidableEq

def plus (t : Tick) : Nib := ⟨t, .future⟩
def minus (t : Tick) : Nib := ⟨t.pred, .past⟩

def Nib.op (n : Nib) : Nib := ⟨n.leg, n.h.op⟩
def Nib.tip (n : Nib) := n.leg.tip n.h

@[simp] lemma plus_tip t : (plus t).tip = t := rfl
@[simp] lemma minus_tip t : (minus t).tip = t := t.succ_pred
@[simp] lemma op_op (n : Nib) : n.op.op = n := by rcases n with ⟨_, _ | _⟩ <;> rfl

lemma nib_ext {n m : Nib} (e : n.tip = m.tip) (h : n.h = m.h) : n = m := by
  rcases n with ⟨l, _|_⟩ <;> rcases m with ⟨k, _|_⟩ <;> try contradiction
  · have w := congrArg Tick.pred e
    change l.succ.pred = k.succ.pred at w
    simp only [Tick.pred_succ] at w
    rw [w]
  · rw [show l = k from e]

lemma Nib.origin (n : Nib) : n = plus n.tip ∨ n = minus n.tip := by
  rcases n with ⟨l, _ | _⟩ <;> simp [plus, minus, Nib.tip]

variable [Stock]

section
variable [UIdx]

def Nib.star (n : Nib) := s.place n.tip
def Nib.shift (n : Nib) (d : ℤ) : Nib := ⟨s.shift d n.leg, n.h⟩
def Nib.skew (n : Nib) := Shop.skew n.leg n.h

structure Sits (t : Tick) (n : Nib) : Prop where
  leg : s.Leg n.leg
  corner : s.Corner n.tip
  star : n.star = t

def Extra (t : Tick) (n : Nib) := Sits t n ∧ n.tip ≠ t

open Classical in
/-- Quiet side (the opposite side gets pinned). -/
def quiet (t : Tick) : Half :=
  if ∃ n, Extra t n ∧ n.h = .future then .future else .past

def axial (t : Tick) : Nib :=
  if quiet t = .past then plus t else minus t

/-- Pair of legs at each corner. -/
def goes (t : Tick) : Nib := ⟨s.outgoing t, .future⟩
def comes (t : Tick) : Nib := ⟨s.incoming t, .past⟩

/-- Origin-of-cycle mark. -/
def Downbeat (t : Tick) := s.N ∣ t.i

/-- Terminal -/
def Ended (t : Tick) := ∃ p : Plug, p.Valid ∧ t = p.tip

@[simp] lemma nib_tip_shift (n : Nib) d :
    (n.shift d).tip = s.shift d n.tip := by
  unfold Nib.tip Nib.shift; cases n.h <;> simp

@[simp] lemma nib_star_shift (n : Nib) d :
    (n.shift d).star = s.shift d n.star := by simp [Nib.star]

@[simp] lemma nib_unshift (n : Nib) d : (n.shift (-d)).shift d = n := by simp [Nib.shift]

lemma plus_shift (t : Tick) d : plus (s.shift d t) = (plus t).shift d := rfl
lemma minus_shift (t : Tick) d : minus (s.shift d t) = (minus t).shift d := by simp [minus, Nib.shift]

variable {t : Tick} {n m : Nib}

lemma Sits.shift (h : Sits t n) d : Sits (s.shift d t) (n.shift d) :=
  ⟨(Score.leg_shift ..).mpr h.leg,
   by simpa using h.corner, by simp [h.star]⟩

lemma Extra.shift (h : Extra t n) d : Extra (s.shift d t) (n.shift d) :=
  ⟨h.1.shift d, by rw [nib_tip_shift]; exact (s.toScore.shift_injective d).ne h.2⟩

@[simp] lemma quiet_shift t d : quiet (s.shift d t) = quiet t := by
  unfold quiet; congr 1
  apply propext
  constructor
  · rintro ⟨n, h, r⟩; exact ⟨n.shift (-d), by simpa using h.shift (-d), r⟩
  · rintro ⟨n, h, r⟩; exact ⟨_, h.shift d, r⟩

lemma axial_shift t d : axial (s.shift d t) = (axial t).shift d := by
  unfold axial; rw [quiet_shift]; split
  · exact plus_shift ..
  · exact minus_shift ..

@[simp] lemma downbeat_shift t d : Downbeat (s.shift d t) ↔ Downbeat t := by
  unfold Downbeat; rw [Score.shift_i]
  exact dvd_add_left (dvd_mul_left _ _)

lemma Ended.shift (h : Ended t) d : Ended (s.shift d t) := by
  obtain ⟨p, h, rfl⟩ := h
  exact ⟨p.shift d, h, (p.tip_shift d).symm⟩

@[simp] lemma ended_shift t d : Ended (s.shift d t) ↔ Ended t :=
  ⟨fun h => by simpa using h.shift (-d), (·.shift _)⟩

lemma Sits.i (h : Sits t n) : n.tip.i = t.i := (show n.star.i = t.i from congrArg Tick.i h.star)

lemma Sits.cases (h : Sits t n) :
    n = plus t ∨ n = minus t ∨ Extra t n := by
  by_cases e : n.tip = t
  · subst t
    exact n.origin.imp id Or.inl
  · exact .inr (.inr ⟨h, e⟩)

lemma sits_step (n : Nib) (h : s.Step n.leg) : Sits n.star n := by
  refine ⟨h.leg, ?_, rfl⟩
  unfold Nib.tip; cases n.h <;> first | exact h.finish | exact h.start

lemma nib_step (n : Nib) (h : s.Step n.leg) :
    s.Adj n.star n.op.star ∨ s.Adj n.op.star n.star := by
  rcases n with ⟨l, _|_⟩
  all_goals first | exact .inl ⟨l, h, rfl, rfl⟩ | exact .inr ⟨l, h, rfl, rfl⟩

lemma nib_skew (n : Nib) :
    n.skew = parity n.tip.i * n.h.sign / 2 + offset n.tip := by
  unfold Nib.skew skew Nib.tip
  cases n.h <;> simp [Half.sign, parity_next]

lemma spot_offset (h : s.Spot t) : offset t = 0 := by rw [offset, h.2]; rfl

lemma plus_skew (h : s.Spot t) : (plus t).skew = parity t.i / 2 := by
  rw [nib_skew, plus_tip, spot_offset h]; simp [plus, Half.sign]

lemma minus_skew (h : s.Spot t) : (minus t).skew = -(parity t.i / 2) := by
  rw [nib_skew, minus_tip, spot_offset h]; simp [minus, Half.sign, neg_div]

def Plug.outlet (p : Plug) : Nib := ⟨p.leg, p.side.op⟩

lemma outlet_tip (p : Plug) : p.outlet.tip = p.tip := Score.armLeg_other ..

lemma Ended.not_cycle (h : Ended t) : ¬ t.row.Cycle := by
  obtain ⟨p, -, rfl⟩ := h; exact id

namespace SetUp

variable (g : SetUp)
include g

lemma sits_spot (h : Sits t n) : s.Spot t :=
  h.star ▸ g.score.place_spot h.corner

lemma sits_goes (h : s.Corner t) : Sits (s.place t) (goes t) :=
  ⟨g.score.outgoing_leg h, g.score.outgoing_corner h, Score.place_outgoing ..⟩

lemma sits_comes (h : s.Corner t) : Sits (s.place t) (comes t) :=
  ⟨g.score.incoming_leg h, g.score.incoming_corner h, Score.place_incoming ..⟩

lemma sits_plus (h : s.Spot t) : Sits t (plus t) := by
  simpa only [plus, goes, h.outgoing, h.fixed] using g.sits_goes h.corner

lemma sits_minus (h : s.Spot t) : Sits t (minus t) := by
  simpa only [minus, comes, h.incoming, h.fixed] using g.sits_comes h.corner

lemma axial_sits (h : s.Spot t) : Sits t (axial t) := by
  unfold axial; split
  · exact g.sits_plus h
  · exact g.sits_minus h

lemma fork_case (h : Extra t n) :
    ∃ x ∈ s.c.sockets, ∃ d,
      n.tip = s.aperture x d ∧ t = s.fork x d ∧
      n.h = if x.side = .unstable then .future else .past := by
  rcases h.1.corner.cases with sp|⟨x, hx, d, e⟩
  · exact (h.2 (sp.fixed.symm.trans h.1.star)).elim
  have a : t = s.fork x d := by rw [← h.1.star, Nib.star, e, g.score.place_aperture]
  refine ⟨x, hx, d, e, a, ?_⟩
  rcases n with ⟨l, _ | _⟩
  case past =>
    rw [g.score.socket_side_incoming h.1.leg e]; rfl
  case future =>
    change l = _ at e
    subst l
    rw [g.score.socket_side_outgoing h.1.leg]; rfl

lemma fork_unique (h : Extra t n) (j : Extra t m) : n = m := by
  obtain ⟨x, hx, d, e, rfl, a⟩ := g.fork_case h
  obtain ⟨y, hy, k, f, w, b⟩ := g.fork_case j
  obtain ⟨rfl, rfl⟩ := g.score.fork_inj hx hy w
  apply nib_ext (e.trans f.symm) (a.trans b.symm)

lemma fork_even (h : Extra t n) : Even t.i := by
  obtain ⟨x, -, d, -, rfl, -⟩ := g.fork_case h
  exact g.score.switch_even ..

lemma fork_cycle (h : Extra t n) : t.row.Cycle := by
  obtain ⟨x, -, d, -, rfl, -⟩ := g.fork_case h; exact trivial

lemma fork_skew (h : Extra t n) : |n.skew| = 3 / 2 := by
  have p : parity n.tip.i = 1 := by rw [h.1.i]; exact ite_eq_left (g.fork_even h)
  obtain ⟨x, -, d, e, -, a⟩ := g.fork_case h
  rw [nib_skew, p, e, offset, g.score.socket_aperture, a]
  change |_ + bendSide x| = _
  unfold bendSide
  split <;> norm_num [Half.sign]

lemma fork_quiet (h : Extra t n) : n.h = quiet t := by
  unfold quiet; split
  · rename_i w; obtain ⟨m, j, e⟩ := w
    rw [g.fork_unique h j, e]
  · rename_i w; cases e : n.h
    · rfl
    · exact (w ⟨_, h, e⟩).elim

lemma axial_of (h : Sits t n) (e : n.h ≠ quiet t) : n = axial t := by
  rcases h.cases with rfl|rfl|j
  · unfold axial; cases q : quiet t
    · rfl
    · exact (e q.symm).elim
  · unfold axial; cases q : quiet t
    · exact (e q.symm).elim
    · rfl
  · exact (e (g.fork_quiet j)).elim

lemma downbeat_cycle (p : s.Post t) (h : Downbeat t) : t.row.Cycle := by
  obtain ⟨k, e⟩ := h
  apply g.margin p k
  rw [e, mul_comm, sub_self, abs_zero]
  exact g.score.n_pos.le

lemma fork_nozero (h : Extra t n) : ¬ Downbeat t :=
  fun d => by
    have u := g.downbeat_cycle h.1.corner.post (by unfold Downbeat; rw [h.1.i]; exact d)
    obtain ⟨_, _, _, e, -⟩ := g.fork_case h
    rw [e] at u; exact u

lemma skew_gap (h : Sits t n) (j : Sits t m) (e : n ≠ m) :
    1 ≤ |n.skew - m.skew| := by
  have w := g.sits_spot h
  have v : |(plus t).skew - (minus t).skew| = 1 := by
    rw [plus_skew w, minus_skew w, sub_neg_eq_add, add_halves, abs_parity]
  have a : |(plus t).skew| = 1 / 2 := by
    rw [plus_skew w]; norm_num [abs_div, abs_parity]
  have b : |(minus t).skew| = 1 / 2 := by
    rw [minus_skew w]; norm_num [abs_div, abs_parity]
  have z {n m : Nib} (h : Extra t n) (l : |m.skew| = 1 / 2) : 1 ≤ |n.skew - m.skew| := by
    have q := abs_sub_abs_le_abs_sub n.skew m.skew
    rw [g.fork_skew h, l] at q
    norm_num at q
    exact q
  rcases h.cases with rfl|rfl|x <;> rcases j.cases with rfl|rfl|y <;> try contradiction
  · exact v.ge
  · rw [abs_sub_comm]; exact z y a
  · rw [abs_sub_comm]; exact v.ge
  · rw [abs_sub_comm]; exact z y b
  · exact z x a
  · exact z x b
  · exact (e (g.fork_unique x y)).elim

lemma corner_skew (t : Tick) :
    ((goes t).skew - (comes t).skew) * parity t.i =
    if (s.socket t).isSome then 2 else 1 := by
  have a : offset (s.place t) = 0 := by rw [offset, Score.socket_place]; rfl
  rw [nib_skew, nib_skew]
  simp only [goes, comes, Nib.tip, Tick.tip, Score.outgoing_i, Tick.succ_i, Score.incoming_i,
    sub_add_cancel, Half.sign]
  unfold Score.outgoing Score.incoming
  cases e : s.socket t with
  | none =>
    simp only [Option.map_none, reduceCtorEq, ite_false, Tick.succ_pred, Option.isSome_none]
    unfold parity; split <;> ring
  | some x =>
    have b : offset t = bendSide x := by rw [offset, e]; rfl
    rw [parity, ite_eq_left (g.score.even_of_socket e)]
    rw [Option.map_some]
    unfold bendSide at b
    have n : Hb.End.stable ≠ Hb.End.unstable := by decide
    cases r : x.side <;> rw [r] at b <;> norm_num [a, b, n,n.symm]

/-! ### Terminal bookkeeping -/

variable {p : Plug}

lemma sits_outlet (h : p.Valid) : Sits p.tip p.outlet := by
  have u := g.score.terminal_spot h p.d
  exact ⟨g.score.armLeg_leg h p.d, by rw [outlet_tip]; exact u.corner,
         by rw [Nib.star, outlet_tip]; exact u.fixed⟩

lemma outlet_skew (h : p.Valid) : p.outlet.skew = -(p.sign / 2) := by
  have u : s.Spot p.tip := g.score.terminal_spot h p.d
  have v : parity p.tip.i = 1 := ite_eq_left (g.score.center_even ..)
  rw [nib_skew, outlet_tip, v, spot_offset u]
  change 1 * p.side.op.sign / 2 + 0 = -(p.side.sign / 2)
  cases p.side <;> norm_num [Half.sign, Half.op]

lemma sits_step_or_end (h : Sits t n) :
    s.Step n.leg ∨ ∃ p : Plug, p.Valid ∧ t = p.tip ∧ n = p.outlet := by
  rcases h.leg.cases with v | ⟨a, v, d, e⟩
  · exact .inl v
  have r : n.h ≠ a.gateSide := by
    intro q
    have := h.corner
    rw [Nib.tip, e, q, Score.armLeg_tip] at this
    exact Score.not_corner_gate _ _ _ this
  have q : n = (Plug.mk a d).outlet := by
    refine Nib.ext e ?_
    change n.h = a.gateSide.op
    revert r; cases n.h <;> cases a.gateSide <;> first | exact fun h => (h rfl).elim | intro; rfl
  subst n
  change (Plug.mk a d).Valid at v
  exact .inr ⟨_, v, h.star.symm.trans (g.sits_outlet v).star, rfl⟩

lemma step_sits (h : Sits t n) (f : ¬Ended t) : s.Step n.leg := by
  rcases g.sits_step_or_end h with v | ⟨p, v, e, -⟩
  · exact v
  · exact (f ⟨p, v, e⟩).elim

lemma ended_tip (h : Ended t) (u : Sits t n) : n.tip = t := by
  by_contra e
  exact h.not_cycle (g.fork_cycle (n := n) ⟨u, e⟩)

lemma ended_even (h : Ended t) : Even t.i := by
  obtain ⟨p, -, rfl⟩ := h
  exact g.score.center_even ..

lemma loud (p : Plug) (h : p.Valid)
    (u : Sits p.tip n) (e : n.h = p.side.op) : n = p.outlet :=
  nib_ext ((g.ended_tip ⟨p, h, rfl⟩ u).trans (outlet_tip p).symm) e

lemma loud_side (h : p.Valid) (u : Sits p.tip n) (k : s.Step n.leg) : n.h = p.side := by
  have e : n.h ≠ p.side.op := by
    intro e
    cases g.loud _ h u e
    exact Score.not_step_armLeg _ _ _ k
  revert e; cases n.h <;> cases p.side <;> simp [Half.op]

lemma loud_unique (h : Ended t) (u : Sits t n) (k : s.Step n.leg)
    (v : Sits t m) (l : s.Step m.leg) : n = m := by
  apply nib_ext ((g.ended_tip h u).trans (g.ended_tip h v).symm)
  obtain ⟨p, h, rfl⟩ := h
  rw [g.loud_side h u k, g.loud_side h v l]

end SetUp
end

/-! ## Reading incidence markings -/

def On (t : Hy Tick) (n : Hy Nib) := Ev (Sits t n)

variable {t : Hy Tick} {n : Hy Nib}

lemma On.ev (h : On t n) : Ev (Sits t n) := h

lemma On.mark (h : On t n) : Mark n.tip := h.ev.mono (·.corner)
lemma On.play (h : On t n) : Play n.leg := h.ev.mono (·.leg)
lemma On.place (h : On t n) : Ev (n.star = t) := h.ev.mono (·.star)

lemma nib_skip (n : Hy Nib) (h : Skip n.leg) : On n.star n :=
  h.ev.mono (sits_step _)

omit [Stock] in
lemma half_cases (h : Hy Half) : Ev (h = .future) ∨ Ev (h = .past) := by
  apply ev_or.mp
  apply Ev.of_forall; intro; cases h <;> simp

lemma skew_lim (n : Hy Nib) : ∃ c, n.skew ↝ₛ c := by
  have u : Ev (|parity n.leg.i|=1) := .of_forall (abs_parity _)
  apply near_num
  change parity n.leg.i / 2 + offset n.tip ≲ 1
  ugrow [u, offset_size n.tip]

variable [SiteCore] [Deal]

lemma On.star (h : On t n) : Star t :=
  (ready.and h.ev).mono fun w => w.1.sits_spot w.2

lemma On.warp (h : On t n) : Ev (warp n.tip = warp t) :=
  (ready.and h.ev).mono fun w => (w.1.warp_place _).symm.trans (congrArg Shop.warp w.2.star)

omit [SiteCore] [Deal] in
lemma On.head (h : On t n) : Ev (head n.tip = head t) :=
  h.ev.mono fun w => (head_place _).symm.trans (congrArg Shop.head w.star)

lemma On.skip (h : On t n) (f : Ev (¬ Ended t)) : Skip n.leg :=
  ((ready.and h.ev).and f).mono fun w => w.1.1.step_sits w.1.2 w.2

lemma Star.plus (h : Star t) : On t (plus t) :=
  (ready.and h.ev).mono fun w => w.1.sits_plus w.2

lemma Star.minus (h : Star t) : On t (minus t) :=
  (ready.and h.ev).mono fun w => w.1.sits_minus w.2

lemma Star.axial (h : Star t) : On t (axial t) :=
  (ready.and h.ev).mono fun w => w.1.axial_sits w.2

lemma Mark.goes (h : Mark t) : On (s.place t) (goes t) :=
  (ready.and h.ev).mono fun w => w.1.sits_goes w.2

lemma Mark.comes (h : Mark t) : On (s.place t) (comes t) :=
  (ready.and h.ev).mono fun w => w.1.sits_comes w.2

lemma On.diff (h : On t n) {m : Hy Nib} (j : On t m) (e : Ev (n ≠ m)) {a b}
    (l : n.skew ↝ₛ a) (r : m.skew ↝ₛ b) : a ≠ b := by
  rintro rfl
  have z := l.sub r
  rw [sub_self] at z
  have u : Ev (1 ≤ |n.skew - m.skew|) := by
    filter_upwards [ready, h.ev, j.ev, e] with _ g h j e using g.skew_gap h j e
  show False
  ugrow [z.sh0, u]

lemma wheel_feather (h : On t n) (k : Skip n.leg) :
    Feather (warp t) (wheel n.leg) (head t) n.skew := by
  suffices f : Feather (warp n.tip) (wheel n.leg) (head n.tip) n.skew from
    f.congr (h.warp.and ((Ev.of_forall rfl).and (h.head.and (.of_forall rfl))))
  rcases half_cases n.h with e|e
  · exact k.feather.1.congr (e.mono fun e => by
      unfold Nib.tip Nib.skew; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩)
  · exact k.feather.2.congr (e.mono fun e => by
      unfold Nib.tip Nib.skew; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩)

lemma meets_tip (p : Hy Plug) : Ev (warp p.tip = p.stop 0) :=
  ready.mono fun g => (g.meets_tip p).1

lemma Fits.raw_feather {p : Hy Plug} (h : Fits p) :
    Feather (warp p.tip) p.raw (head p.tip) p.outlet.skew := by
  apply h.plume.symm.congr
  filter_upwards [ready, h.valid, h.tip.fixed] with _ g h e
  rw [head, e, (g.meets_tip p).1, (g.meets_tip p).2, g.outlet_skew h]
  exact ⟨rfl, rfl, rfl, rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
