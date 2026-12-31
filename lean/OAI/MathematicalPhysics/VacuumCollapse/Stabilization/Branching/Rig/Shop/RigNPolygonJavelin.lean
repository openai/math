module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.RigNPolygonShim
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

open scoped Names

open_stabilization_methods

/-!
# The family of legs

Combine the two kinds of legs (short steps and gate legs). At each
end we have a center, an offset, and momentum at the resulting
offset point. Separate the normalization for the whole leg,
propagated by geodesic flow, from the normalization at one end,
given by pitch at the center (or the gate prescription).

We get flight, offset, turn, echo, continuity and gain laws.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

def aft (t : Tick) : Nib := ⟨t, .past⟩

@[simp] lemma aft_tip t : (aft t).tip = t.succ := rfl

lemma nib_sides (n : Nib) : n = plus n.leg ∨ n = aft n.leg := by
  rcases n with ⟨_, _|_⟩ <;> simp [plus, aft]

variable [Stock]

section
variable [UIdx]

def plate (t : Tick) (x : Param) := M (pin x) (center t x)

def baton (t : Tick) (x : Param) := Z (pin x) (center t x)

namespace Nib

variable (n : Nib) (x : Param)
open Classical

/-- Leg-normalized momentum -/
def p :=
  if s.Step n.leg then (rod n.leg x).note n.h
  else if s.Corner n.tip then ((socketKey n.leg).back x).2
  else ((socketKey n.leg).seat x).2

/-- Course at a corner -/
def vane :=
  if s.Step n.leg then slash n.leg n.h (rod n.leg x) (plate n.tip x)
  else (socketKey n.leg).cast x (center n.tip x)

/-- Offset in units of `scale` -/
def push : V 3 :=
  if s.Step n.leg then (if n.h = .past then shim n.leg x else 0)
  else if s.Corner n.tip then (socketKey n.leg).shim x
  else 0

def event := center n.tip x + offsetBy (n.push x)

def phase : Phase := (sp (n.event x), n.p x)

def f :=
  if s.Corner n.tip then pitch (pin x) (center n.tip x) (n.p x) else 1

/-- End normalization -/
def u := (n.f x)⁻¹ • n.p x

def bill := n.p x ⬝ᵥ n.push x

def Flies :=
  Through (M (pin x)) pit (time n.tip x) (n.phase x) (time n.op.tip x) ∧
  ray (M (pin x)) (time n.tip x) (n.phase x) (time n.op.tip x) = n.op.phase x

lemma event_time : n.event x 0 = time n.tip x := by simp [event, time, offset_time]

lemma event_sp : sp (n.event x) = sp (center n.tip x) + scale • n.push x := by
  simp [event, offsetBy, sp_add]

variable {n x}

lemma Flies.hit (h : n.Flies x) :
    Hit (M (pin x)) pit (n.event x) (n.p x) (n.op.event x) := by
  rw [Hit, event_time, event_time]
  exact ⟨h.1, congrArg Prod.fst h.2⟩

lemma Flies.op (h : n.Flies x) : n.op.Flies x := by
  rw [Flies, op_op, ← h.2]
  exact ⟨h.1.rev, h.1.lives.back⟩

lemma f_corner (h : s.Corner n.tip) : n.f x = pitch (pin x) (center n.tip x) (n.p x) := ite_eq_left h

lemma p_step (j : s.Step n.leg) (x) : n.p x = (rod n.leg x).note n.h := ite_eq_left j
lemma vane_step (j : s.Step n.leg) (x) :
    n.vane x = slash n.leg n.h (rod n.leg x) (plate n.tip x) := ite_eq_left j

lemma push_step (j : s.Step n.leg) (x) :
    n.push x = if n.h = .past then shim n.leg x else 0 := ite_eq_left j

end Nib

def gain (t : Tick) (x : Param) := (plus t).f x / (aft t).f x

section

variable {t} (j : s.Step t)
include j

lemma plus_p x : (plus t).p x = (rod t x).p := Nib.p_step j _
lemma aft_p x : (aft t).p x = (rod t x).q := Nib.p_step j _

lemma plus_push x : (plus t).push x = 0 := Nib.push_step j _
lemma aft_push x : (aft t).push x = shim t x := Nib.push_step j _

lemma plus_event x : (plus t).event x = center t x := by
  simp [Nib.event, plus_push j, offsetBy]
lemma aft_event x : (aft t).event x = anvil t x := by rw [Nib.event, aft_push j]; rfl

lemma plus_f x : (plus t).f x = pitch (pin x) (center t x) (rod t x).p := by
  rw [Nib.f_corner (n := plus t) j.start, plus_p j]; rfl
lemma aft_f x : (aft t).f x = pitch (pin x) (center t.succ x) (rod t x).q := by
  rw [Nib.f_corner (n := aft t) j.finish, aft_p j]; rfl

end

namespace Plug

variable (p : Plug)
def inlet : Nib := ⟨p.leg, p.side⟩

@[simp] lemma inlet_tip : p.inlet.tip = p.gatePost := Score.armLeg_tip ..
lemma inlet_op : p.inlet.op = p.outlet := rfl

lemma not_step : ¬s.Step p.leg := s.not_step_armLeg _ _

lemma no_cable : ¬s.Corner p.inlet.tip := by rw [p.inlet_tip]; exact s.not_corner_gate _ _

lemma leg_cases {n : Nib} (e : n.leg = p.leg) : n = p.inlet ∨ n = p.outlet := by
  by_cases h : n.h = p.side
  · exact .inl (Nib.ext e h)
  exact .inr (Nib.ext e (show n.h = p.side.op by
    generalize p.side = a at *; cases a <;> cases k : n.h <;> first | rfl | contradiction))

lemma faces :
    (p.side = .future ∧ plus p.leg = p.inlet ∧ aft p.leg = p.outlet) ∨
    (p.side = .past ∧ plus p.leg = p.outlet ∧ aft p.leg = p.inlet) := by
  unfold inlet outlet
  cases p.side
  · exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩

lemma inlet_leg : p.inlet.leg = p.leg := rfl

lemma inlet_p x : p.inlet.p x = (p.seat x).2 := by
  rw [Nib.p, p.inlet_leg, ite_eq_right p.not_step, ite_eq_right p.no_cable, leg_key]
lemma inlet_push x : p.inlet.push x = 0 := by
  rw [Nib.push, p.inlet_leg, ite_eq_right p.not_step, ite_eq_right p.no_cable]
lemma inlet_event x : p.inlet.event x = p.start x := by
  simp [Nib.event, inlet_push, gate_center, offsetBy]
lemma inlet_f x : p.inlet.f x = 1 := ite_eq_right p.no_cable
lemma inlet_u x : p.inlet.u x = (p.seat x).2 := by simp [Nib.u, inlet_p, inlet_f]
lemma inlet_phase x : p.inlet.phase x = p.seat x := by simp [Nib.phase, inlet_event, inlet_p, start]
lemma outlet_leg : p.outlet.leg = p.leg := rfl

end Plug

namespace SetUp

variable (g : SetUp) {p : Plug} (v : p.Valid)
include g v

lemma cable : s.Corner p.outlet.tip := (g.sits_outlet v).corner

lemma outlet_p x : p.outlet.p x = (p.back x).2 := by
  rw [Nib.p, p.outlet_leg, ite_eq_right p.not_step, ite_eq_left (g.cable v), leg_key]
omit g v in
lemma outlet_vane (p : Plug) x : p.outlet.vane x = p.cast x (center p.tip x) := by
  rw [Nib.vane, p.outlet_leg, ite_eq_right p.not_step, leg_key, outlet_tip]
lemma outlet_push x : p.outlet.push x = p.shim x := by
  rw [Nib.push, p.outlet_leg, ite_eq_right p.not_step, ite_eq_left (g.cable v), leg_key]

lemma outlet_event x : p.outlet.event x = p.stop x := by
  rw [Nib.event, outlet_tip, g.outlet_push v, g.terminal_site _ v, Plug.site, sub_add_cancel]
lemma outlet_f x : p.outlet.f x = p.fare x (p.site x) := by
  rw [Nib.f_corner (g.cable v), outlet_tip, g.terminal_site _ v, g.outlet_p v]; rfl

lemma outlet_phase x : p.outlet.phase x = p.back x := by
  simp [Nib.phase, g.outlet_event v, g.outlet_p v, Plug.stop]
lemma plug_span x : span p.leg x = p.sign * (p.leave - p.enter) := by
  change time (aft p.leg).tip x - time (plus p.leg).tip x = _
  rcases p.faces with ⟨a, b, c⟩|⟨a, b, c⟩ <;>
    simp [b, c, outlet_tip, gate_time, g.terminal_time v, Plug.sign, a, Half.sign]

end SetUp
end

/-! ## Echo -/

section

variable [UIdx] {n : Nib} (h : s.Leg n.leg)
include h

lemma peg_tip : s.Post n.tip := by rcases n with ⟨_, _|_⟩; exact h.finish; exact h.start

omit h in
lemma gate_split (v : s.Leg n.leg) (j : ¬s.Step n.leg) :
    ∃ p : Plug, p.Valid ∧ n.leg = p.leg := by
  rcases v.cases with w | ⟨a, k, d, e⟩
  · contradiction
  · exact ⟨⟨a, d⟩, k, e⟩

lemma cable_shift (j : ¬s.Step n.leg) d :
    socketKey (n.shift d).leg = (socketKey n.leg).shift d := by
  obtain ⟨p, _, e⟩ := gate_split h j
  change socketKey (s.shift d n.leg) = _
  rw [e, ← p.leg_shift, leg_key, leg_key]

namespace Chime

variable [SiteCore] [Deal] {x} (c : Chime x)
open Classical
include c

omit h in
lemma plate_echo {t} (v : s.Post t) d : plate (s.shift d t) x = plate t x := by
  rw [plate, c.center_echo v, c.reprise, c.key.m_echo]; rfl

omit h in
lemma baton_echo {t} (v : s.Post t) d : baton (s.shift d t) x = baton t x := by
  rw [baton, c.center_echo v, c.reprise, c.key.z_echo]; rfl

lemma p_echo d : (n.shift d).p x = n.p x := by
  have e : (n.shift d).leg = s.shift d n.leg := rfl
  simp only [Nib.p, nib_tip_shift, e, Score.step_shift, Score.corner_shift]
  by_cases j : s.Step n.leg
  · rw [ite_eq_left j, ite_eq_left j, c.rod_echo j]; rfl
  · rw [ite_eq_right j, ite_eq_right j, ← e, cable_shift h j]; rfl

lemma push_echo d : (n.shift d).push x = n.push x := by
  have e : (n.shift d).leg = s.shift d n.leg := rfl
  simp only [Nib.push, nib_tip_shift, e, Score.step_shift, Score.corner_shift]
  by_cases j : s.Step n.leg
  · rw [ite_eq_left j, ite_eq_left j, c.shim_shift]; rfl
  · rw [ite_eq_right j, ite_eq_right j, ← e, cable_shift h j, c.shim_echo c.key]

lemma vane_echo d : (n.shift d).vane x = n.vane x := by
  have e : (n.shift d).leg = s.shift d n.leg := rfl
  simp only [Nib.vane, nib_tip_shift, e, Score.step_shift]
  by_cases j : s.Step n.leg
  · rw [ite_eq_left j, ite_eq_left j, c.rod_echo j, c.plate_echo (peg_tip h), slash, (c.warps ..).2.2]
    rfl
  · rw [ite_eq_right j, ite_eq_right j, ← e, cable_shift h j, c.center_echo (peg_tip h), cast_shift c.setup c.key]

lemma phase_echo d : (n.shift d).phase x = n.phase x := by
  rw [Nib.phase, Nib.phase, c.p_echo h, Nib.event_sp, Nib.event_sp, nib_tip_shift,
    c.center_echo (peg_tip h), post_sp, c.push_echo h]

lemma f_echo d : (n.shift d).f x = n.f x := by
  simp only [Nib.f, nib_tip_shift, Score.corner_shift]
  rw [c.center_echo (peg_tip h), c.key.echo_pitch c.setup, c.p_echo h]

lemma u_echo d : (n.shift d).u x = n.u x := by
  rw [Nib.u, Nib.u, c.f_echo h, c.p_echo h]

omit h in
lemma gain_echo {t} (j : s.Leg t) d : gain (s.shift d t) x = gain t x :=
  congrArg₂ (·/·) (c.f_echo (n := plus t) j d) (c.f_echo (n := aft t) j d)

end Chime
end

/-! ## Velocity and offset control -/

variable {x : Hy Param} {t : Hy Tick} {n : Hy Nib}

/-- An incidence of a playable leg -/
def Sound (n : Hy Nib) := Play n.leg

lemma Play.sndPlus (j : Play t) : Sound (Shop.plus t) := j
lemma Play.sndAft (j : Play t) : Sound (Shop.aft t) := j
lemma On.sound (h : On t n) : Sound n := h.play
lemma Sound.play (v : Sound n) : Play n.leg := v
lemma Sound.op (v : Sound n) : Sound n.op := v

lemma Sound.tip (v : Sound n) : Peg n.tip := v.play.ev.mono peg_tip
lemma Sound.sits (v : Sound n) (j : Mark n.tip) : On n.star n :=
  (v.play.ev.and j.ev).mono fun e => ⟨e.1, e.2, rfl⟩

lemma Sound.cases (v : Sound n) :
    Skip n.leg ∨ ∃ p : Hy Plug, Fits p ∧ (Ev (n = p.inlet) ∨ Ev (n = p.outlet)) := by
  rcases v.play.cases with j|⟨p, f, e⟩
  · exact .inl j
  · exact .inr ⟨p, f, ev_or.mp (e.mono fun h => p.leg_cases h)⟩

variable [SiteCore] [Deal]

lemma Sound.gate (v : Sound n) (h : Ev (¬s.Corner n.tip)) :
    ∃ p : Hy Plug, Fits p ∧ Ev (n = p.inlet) := by
  rcases v.cases with j | ⟨p, f, e|e⟩
  · exact False.elim ((ev_not.mp h) (nib_skip n j).mark)
  · exact ⟨p, f, e⟩
  · exfalso
    apply ev_not.mp h
    filter_upwards [ready, f.valid, e] with i g a w
    rw [w]; exact g.cable a

structure Sturdy (x : Hy Param) (n : Hy Nib) : Prop where
  mass : ‖n.p x‖ ≐ 1
  push : ‖n.push x‖ ≲ 1
  cont_p : Ev (ContinuousWithinAt n.p cube x)
  cont_push : Ev (ContinuousWithinAt n.push cube x)

omit [SiteCore] [Deal] in
lemma sturdy_of (P D : Hy (Param → V 3))
    (e : Ev (n.p = P ∧ n.push = D))
    (m : ‖P x‖ ≐ 1) (v : ‖D x‖ ≲ 1)
    (c : Ev (ContinuousWithinAt P cube x))
    (k : Ev (ContinuousWithinAt D cube x)) :
    Sturdy x n := by
  have r : Ev (‖n.p x‖ = ‖P x‖ ∧ ‖n.push x‖ = ‖D x‖) :=
    e.mono fun w => by rw [w.1, w.2]; exact ⟨rfl, rfl⟩
  exact ⟨by ugrow [m, r], by ugrow [v, r],
    (c.and e).mono (fun u => by rw [u.2.1]; exact u.1),
    (k.and e).mono (fun u => by rw [u.2.2]; exact u.1)⟩

variable [ChangeAPI]

namespace Sound
open SmoothBranching.Extensions

variable (v : Sound n) (hx : SetDial x)
include v hx

lemma sturdy : Sturdy x n := by
  rcases v.cases with j | ⟨p, f, e|e⟩
  · rcases ev_or.mp (Ev.of_forall (nib_sides n)) with a|a
    · refine sturdy_of (fun z => (rod n.leg z).p) (fun _ => 0) ?_ (j.bright hx).p
        (by simp; ugrow []) ((j.cont_rod hx).mono fun h => h.snd.fst.sp)
        (.of_forall (by intro; exact continuousWithinAt_const))
      filter_upwards [j.ev, a] with i h b
      exact ⟨(congrArg Nib.p b).trans (funext (plus_p h)),
        (congrArg Nib.push b).trans (funext (plus_push h))⟩
    · refine sturdy_of (fun z => (rod n.leg z).q) _ ?_ (j.bright hx).q
        (j.shim_size hx) ((j.cont_rod hx).mono fun h => h.snd.snd.sp) (j.cont_shim hx)
      filter_upwards [j.ev, a] with i h b
      exact ⟨(congrArg Nib.p b).trans (funext (aft_p h)),
        (congrArg Nib.push b).trans (funext (aft_push h))⟩
  · refine sturdy_of (fun z => (p.seat z).2) (fun _ => 0) ?_ (f.seat_mass hx)
      (by simp; ugrow []) ((f.cont_seat.and hx.mem).mono fun w => (w.1 _ w.2).snd)
      (.of_forall (by intro; exact continuousWithinAt_const))
    exact e.mono fun u => by rw [u]; exact ⟨funext (Plug.inlet_p _), funext (Plug.inlet_push _)⟩
  · refine sturdy_of (fun z => (p.back z).2) _ ?_ (f.back_mass hx)
      (f.shim_size hx) ((f.cont_back hx).mono fun w => w.snd) (f.cont_shim hx)
    filter_upwards [ready, f.valid, e] with i g h w
    rw [w]; exact ⟨funext (g.outlet_p h), funext (g.outlet_push h)⟩

lemma mass : ‖n.p x‖ ≐ 1 := (v.sturdy hx).mass

lemma close : n.event x ≋[s.r / s.b^6] center n.tip x := by
  have w := offset_size_bound (v.sturdy hx).push
  exact (Close.at_zero.mpr w).like (.of_forall (by intro; rw [Nib.event]; abel))

lemma cont : Ev (ContinuousWithinAt n.phase cube x) := by
  have u := v.sturdy hx
  filter_upwards [hx.cont_center v.tip, u.cont_p, u.cont_push] with i c k h
  exact (c.add h.shOffset).sp.prodMk k

lemma freq : n.f x ≐ 1 ∧ Ev (0 < n.f x) := by
  by_cases j : Mark n.tip
  · have e : Ev (n.f x = pitch (pin x) (center n.tip x) (n.p x)) := j.ev.mono Nib.f_corner
    ugrow [e, (hx.central j).pitch_good hx.small (v.mass hx)]
  · have e : Ev (n.f x = 1) := (ev_not.mpr j).mono fun h => ite_eq_right h
    ugrow [e]

lemma cont_f : Ev (ContinuousWithinAt n.f cube x) := by
  by_cases j : Mark n.tip
  · filter_upwards [j.ev, hx.key, hx.cont_center v.tip, (v.sturdy hx).cont_p,
      (hx.central j).plumb_at hx.small, vector_ne (v.mass hx)] with i a k c d g p
    unfold Nib.f; simp only [ite_eq_left a]; exact k.cont_pitch c d g p
  filter_upwards [ev_not.mpr j] with i a
  unfold Nib.f; simp only [ite_eq_right a]; exact continuousWithinAt_const

lemma u_mass : ‖n.u x‖ ≐ 1 := by unfold Nib.u; vgrow [v.freq hx, v.mass hx]

lemma cont_u : Ev (ContinuousWithinAt n.u cube x) := by
  filter_upwards [v.cont_f hx, (v.sturdy hx).cont_p, (v.freq hx).2] with i c k f
  exact (c.inv₀ f.ne').smul k

end Sound

/-! ## Flight and gain -/

namespace Fits

variable {p : Hy Plug} (h : Fits p) {t : Hy Tick} (e : Ev (t = p.leg))
  (hx : SetDial x)
include h e

omit [ChangeAPI] in
lemma span_length (x : Hy Param) : Ev (s.b^2 ≤ span t x) ∧ span t x ≲ 1 := by
  obtain ⟨_, v, c⟩ := signNear p
  have a : Ev (span t x = p.sign * (p.leave - p.enter)) := by
    filter_upwards [ready, h.valid, e] with i g j w
    rw [w, g.plug_span j]
  drum [a, h.duration, v.shA c]

omit e [ChangeAPI] in
lemma flies (hx : SetDial x) : Ev (p.inlet.Flies x) := by
  filter_upwards [ready, h.valid, h.flow hx] with i g j w
  rw [Nib.Flies, p.inlet_op, outlet_tip, p.inlet_tip, gate_time, g.terminal_time j,
    p.inlet_phase, g.outlet_phase j]
  exact w

end Fits

namespace Play

variable (h : Play t) (hx : SetDial x)
include h hx

lemma span_bound : Ev (s.b^2 ≤ span t x) ∧ span t x ≲ 1 := by
  rcases h.cases with j|⟨p, v, e⟩
  · drum [j.span_size hx]
  · exact v.span_length e x

lemma duration : Ev (time t x < time t.succ x) :=
  ((h.span_bound hx).1.and ready).mono fun w => sub_pos.mp ((pow_pos w.2.b_pos 2).trans_le w.1)

lemma flies : Ev ((plus t).Flies x) := by
  rcases h.cases with j|⟨p, v, e⟩
  · filter_upwards [j.ev, j.solves hx, (j.bay hx).hit (j.on_time hx)] with i k u a
    rw [Nib.Flies, show (plus t).op = aft t from rfl, aft_tip, plus_tip,
      Nib.phase, Nib.phase, plus_p k, aft_p k, plus_event k, aft_event k, time, time, ← anvil_time]
    exact ⟨a.1, u.exit⟩
  · filter_upwards [e, v.flies hx] with i a b
    rw [a]
    rcases p.faces with ⟨_, j, _⟩|⟨_, j, _⟩ <;> rw [j]
    · exact b
    · exact b.op

lemma gain_pos : Ev (0 < gain t x) :=
  ((h.sndPlus.freq hx).2.and (h.sndAft.freq hx).2).mono fun e => div_pos e.1 e.2

lemma cont_gain : Ev (ContinuousWithinAt (gain t) cube x) := by
  filter_upwards [h.sndPlus.cont_f hx, h.sndAft.cont_f hx, (h.sndAft.freq hx).2] with i c d v
  exact c.div d v.ne'

end Play

lemma Sound.flies (v : Sound n) (hx : SetDial x) : Ev (n.Flies x) := by
  filter_upwards [v.play.flies hx] with i h
  rcases nib_sides n with a|a
  · rwa [a]
  · rw [a]; exact h.op

lemma Skip.gain_error (j : Skip t) (hx : SetDial x) : gain t x - 1 ≺ s.ε := by
  have c : (plus t).f x ≋[unit * s.ρ] (aft t).f x :=
    (j.fee hx).symm.like (j.ev.mono fun v => by rw [plus_f v, aft_f v])
  have a := j.play.sndAft.freq hx
  have e : Ev (gain t x - 1 = ((plus t).f x - (aft t).f x) / (aft t).f x) :=
    a.2.mono fun g => by rw [sub_div, div_self g.ne', gain]
  drum [e, c.val, a]

lemma Play.gain_range (h : Play t) (hx : SetDial x) : Ev (gain t x ∈ Icc band⁻¹ band) := by
  have lo : 1 < band := (by norm_num : (1 : ℝ)<2).trans_le band_min
  have b := zero_lt_one.trans lo
  rcases h.cases with j | ⟨p, v, e⟩
  · have u : gain t x ↝ₛ 1 := by
      have g : gain t x - 1 ↝ₛ 0 := near_zero_iff.mpr (by drum [j.gain_error hx])
      simpa using g.add (.const 1)
    exact u.mem (Icc_mem_nhds ((inv_lt_one₀ b).mpr lo) lo)
  filter_upwards [ready, v.valid, e, v.fare hx] with i g a w k
  rw [w, gain]
  rcases p.faces with ⟨_, r, s⟩|⟨_, r, s⟩ <;> rw [r, s, g.outlet_f a, p.inlet_f]
  · rw [one_div]
    have z := (inv_pos.mpr b).trans_le k.1
    exact ⟨(inv_le_inv₀ b z).mpr k.2, (inv_le_comm₀ z b).mpr k.1⟩
  · rwa [div_one]

section

omit [SiteCore] [Deal] [ChangeAPI]
variable [UIdx]

def route (t : Tick) (x : Param) :=
  ray (M (pin x)) (time t x) ((plus t).phase x)

def waypoint (t : Tick) (x : Param) (r : ℝ) := tx r (route t x r).1

def stretch (t : Tick) (x : Param) := Icc (time t x) (time t.succ x)

namespace Nib

variable {x : Param} {t : Tick} {r : ℝ}

lemma Flies.tail (h : (plus t).Flies x) (hr : r ∈ stretch t x) :
    route t x r = ray (M (pin x)) (time t.succ x) ((aft t).phase x) r := by
  have w := h.1.lives.comp (h.1.lives.sub (Icc_subset_uIcc hr))
  rw [h.2] at w; exact w.symm

lemma Flies.weaves (h : (plus t).Flies x) (hr : r ∈ stretch t x) :
    Chord (M (pin x)) ((plus t).event x) (waypoint t x r) ∧
    Chord (M (pin x)) (waypoint t x r) ((aft t).event x) := by
  have s : pit ⊆ Cyl.inside := pit_sub.trans arena_inside
  have a := Icc_subset_uIcc hr
  have b : Hit (M (pin x)) Cyl.inside ((aft t).event x) ((aft t).p x) (waypoint t x r) := by
    rw [Hit, event_time, waypoint, h.tail hr, sp_tx, tx_zero]
    have v : r ∈ uIcc (time t.succ x) (time t x) := by rwa [uIcc_comm]
    exact ⟨(h.op.1.sub v).mono s, rfl⟩
  constructor
  · refine ⟨by rw [event_time]; exact hr.1, (plus t).p x, ?_⟩
    rw [Hit, event_time, waypoint, sp_tx]
    exact ⟨(h.1.sub a).mono s, rfl⟩
  exact ⟨by rw [event_time]; exact hr.2, _, b.rev⟩

end Nib

lemma SetUp.route_gate (g : SetUp) (p : Plug) (v : p.Valid) {x : Param} (h : (plus p.leg).Flies x)
    {r} (hr : r ∈ stretch p.leg x) :
    r ∈ uIcc p.enter p.leave ∧ route p.leg x r = ray (M (pin x)) p.enter (p.seat x) r := by
  have u : r ∈ uIcc (time (plus p.leg).tip x) (time (aft p.leg).tip x) := Icc_subset_uIcc hr
  rcases p.faces with ⟨_, a, b⟩|⟨_, a, b⟩ <;>
    rw [a, b, outlet_tip, p.inlet_tip, gate_time, g.terminal_time v] at u
  · refine ⟨u, ?_⟩
    change ray _ (time (plus p.leg).tip _) _ _ = _
    rw [a, p.inlet_phase, p.inlet_tip, gate_time]
  · rw [uIcc_comm] at u
    refine ⟨u, ?_⟩
    rw [h.tail hr]
    change ray _ (time (aft p.leg).tip _) _ _ = _
    rw [b, p.inlet_phase, p.inlet_tip, gate_time]

end

lemma Play.track (h : Play t) (hx : SetDial x) {r : Hy ℝ} (hr : Ev (r ∈ stretch t x)) :
    ‖(route t x r).2‖ ≐ 1 := by
  rcases h.cases with j|⟨p, f, e⟩
  · have u : Ev (r ∈ Icc (center t x 0) (anvil t x 0)) :=
      hr.mono fun v => by rw [anvil_time]; exact v
    have k : Ev (‖(route t x r).2‖ =
        ‖(ray (M (pin x)) (center t x 0)
          (sp (center t x), (feed (pin x) (center t x) (anvil t x)).p) r).2‖) :=
      j.ev.mono fun v => by rw [route, Nib.phase, plus_p v, plus_event v]; rfl
    ugrow [k, (j.bay hx).track u]
  · have w : Ev (r ∈ uIcc p.enter p.leave ∧ ‖(route t x r).2‖ =
        ‖(ray (M (pin x)) p.enter (p.seat x) r).2‖) := by
      filter_upwards [ready, f.valid, e, h.flies hx, hr] with i g v a b c
      rw [a] at b c ⊢
      obtain ⟨u, k⟩ := g.route_gate p v b c
      rw [k]; exact ⟨u, rfl⟩
    ugrow [(ev_and.mp w).2, f.track hx (ev_and.mp w).1]

/-! ## The bill -/

section

omit [SiteCore] [Deal] [ChangeAPI]
variable [UIdx]

def cost (t : Tick) (x : Param) := (aft t).bill x - (plus t).bill x

def debt (t : Tick) (x : Param) := delay s x t * (aft t).f x

lemma SetUp.cost_gate (g : SetUp) {p : Plug} (v : p.Valid) x :
    cost p.leg x = p.sign * ((p.back x).2 ⬝ᵥ p.shim x) := by
  rcases p.faces with ⟨a, b, c⟩|⟨a, b, c⟩ <;>
    simp [cost, b, c, Nib.bill, p.inlet_push, g.outlet_p v, g.outlet_push v, Plug.sign, a, Half.sign]

lemma SetUp.debt_gate (g : SetUp) {p : Plug} (v : p.Valid) x :
    debt p.leg x = p.sign * (p.sign * delay s x p.leg * p.ticket x (p.site x)) := by
  rcases p.faces with ⟨a, _, c⟩|⟨a, _, c⟩
  · simp [debt, c, g.outlet_f v, Plug.sign, a, Plug.ticket, Half.sign]
  · simp [debt, c, p.inlet_f, Plug.sign, a, Plug.ticket, Half.sign]

def Nib.miss (n : Nib) (x : Param) :=
  n.u x ⬝ᵥ ((n.phase x).1 - sp (center n.tip x))

def mismatch (t : Tick) (x : Param) :=
  ((aft t).miss x - gain t x * (plus t).miss x) / (s.r * s.L)

lemma Nib.miss_eq (n : Nib) (x) : n.miss x = scale * n.bill x / n.f x := by
  change ((n.f x)⁻¹ • n.p x) ⬝ᵥ (sp (n.event x) - _) = _
  rw [event_sp, add_sub_cancel_left, dotProduct_smul, smul_dotProduct, bill]
  simp only [smul_eq_mul]
  ring

lemma SetUp.mismatch_error (g : SetUp) {t x}
    (v : 0 < (plus t).f x) (w : 0 < (aft t).f x) :
    mismatch t x - delay s x t / s.b^5 = (cost t x - debt t x) / (s.b^5 * (aft t).f x) := by
  have r : 0 < s.r * s.L := mul_pos g.r_pos g.L_pos
  have b : 0 < s.b ^5 := pow_pos g.b_pos _
  rw [mismatch, Nib.miss_eq, Nib.miss_eq, gain, cost, debt, scale]
  generalize s.r * s.L = d at *
  generalize s.b^5 = e at *
  field_simp

end

namespace Play

variable (h : Play t) (hx : SetDial x)
include h hx

lemma pays : cost t x ≋[s.b^60] debt t x := by
  rcases h.cases with j|⟨p, v, e⟩
  · apply (j.pays hx).like
    exact j.ev.mono fun a => by
      simp [cost, debt, Nib.bill, plus_push a, aft_p a, aft_push a, aft_f a]
  · obtain ⟨_, b, _⟩ := signNear p
    apply (((v.pays hx).scale b.shR).mono (by ugrow [])).like
    filter_upwards [ready, v.valid, e] with i g w k
    rw [k, g.cost_gate w, g.debt_gate w]
    rfl

lemma pays_shim : Ev (|mismatch t x - delay s x t / s.b^5| ≤ 1 / s.b^2) := by
  have e : Ev (mismatch t x - delay s x t / s.b^5 = (cost t x - debt t x) / (s.b^5 * (aft t).f x)) := by
    filter_upwards [ready, (h.sndPlus.freq hx).2, (h.sndAft.freq hx).2] with i g v w
      using g.mismatch_error v w
  drum [e, (h.pays hx).val, h.sndAft.freq hx]

end Play

/-! ## Vane and turn -/

lemma SetDial.cont_plate (hx : SetDial x) (j : Peg t) :
    Ev (ContinuousWithinAt (plate t) cube x) := by
  filter_upwards [hx.key, hx.cont_center j] with i k c
  exact (pin_cont.continuousAt.continuousWithinAt.prodMk c).shThen (k.cont_m _)

lemma SetDial.cont_baton (hx : SetDial x) (j : Peg t) :
    Ev (ContinuousWithinAt (baton t) cube x) := by
  filter_upwards [hx.key, hx.cont_center j] with i k c
  exact (pin_cont.continuousAt.continuousWithinAt.prodMk c).shThen (k.cont_z _)

namespace On

variable (h : On t n)
include h

omit [ChangeAPI] in
lemma split :
    Skip n.leg ∨ ∃ p : Hy Plug, Fits p ∧ Ev (t = p.tip) ∧ Ev (n = p.outlet) := by
  have q := ev_or.mp ((ready.and h.ev).mono fun w => w.1.sits_step_or_end w.2)
  rcases q with j|j
  · exact .inl j
  · obtain ⟨p, k⟩ := ev_exists.mp j
    exact .inr ⟨p, k.left, k.right.left, k.right.right⟩

omit [ChangeAPI] in
lemma aligned : Ev (center n.tip = center t) := by
  filter_upwards [h.ev, ready] with i v g
  rw [← v.star]
  exact (funext (g.center_place v.corner.post)).symm

lemma throwing (hx : SetDial x) :
    Throwing (pin x) t (center t x) n (n.p x) (n.vane x) := by
  have w := hx.warp h.star.mark
  rcases h.split with j | ⟨p, k, e, r⟩
  · have b := (j.bay hx).throwing h w
    refine ⟨h, b.feather.congr ?_, h.sound.mass hx, ?_⟩
    · filter_upwards [j.ev, h.aligned] with i v l
      rw [Nib.vane_step v, plate, l]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · filter_upwards [j.ev, h.aligned, b.throws] with i v l a
      rw [Nib.p_step v, Nib.vane_step v, plate, l]
      exact a
  · have c := hx.central h.star.mark
    have d : center t x ≋[s.b^75] Shop.warp p.tip := w.trans (.of_eq (e.mono fun v => congrArg Shop.warp v))
    have a := k.cast_sec hx ((d.trans (.of_eq (meets_tip _))).mono (by drum []))
    refine ⟨h, ((k.raw_feather.echo (z' := center t x) (by drum [d])).paste a).congr ?_, h.sound.mass hx, ?_⟩
    · filter_upwards [e, r] with i v l
      rw [l, v, SetUp.outlet_vane]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · filter_upwards [ready, k.valid, e, r, (k.casting hx c).2.1] with i g u v l j
      rwa [l, g.outlet_p u, SetUp.outlet_vane, ← v]

lemma cont_vane (hx : SetDial x) :
    Ev (ContinuousWithinAt n.vane cube x) := by
  rcases h.split with j | ⟨p, k, _, r⟩
  · filter_upwards [j.ev, hx.cont_plate h.mark.peg, (h.sound.sturdy hx).cont_p, j.cont_rod hx,
      (hx.central h.mark).plumb_at hx.small, vector_ne (h.sound.mass hx)] with i v g c d a e
    have q : Plumb (plate n.tip x) := a
    have u := (g.prodMk c).shThen (cd_vel (n := 1) q.sliced e).continuousAt
    rw [funext (Nib.vane_step v)]
    rw [funext (Nib.p_step v)] at u
    exact (d.fst.smul u).const_smul (amp n.leg)⁻¹
  · filter_upwards [r, hx.cont_plate k.tip.mark.peg, k.cont_back hx,
      (k.casting hx (hx.central k.tip.mark)).2.2] with i j g c w
    rw [j, funext (SetUp.outlet_vane _)]
    exact (g.prodMk c.snd).shThen w

end On

/-! ## Middle clearance -/

namespace SetUp

omit [ChangeAPI] [SiteCore] [Deal]
variable [UIdx] (g : SetUp)
include g

/-- There can be no star between the ends of a leg, with null
sublinks accounted for by forward step adjacencies whenever both
ends of the sublink are corners. -/
lemma no_between {t k} (h : s.Leg t)
    (a : s.Corner t → s.Adj (s.place t) k)
    (b : s.Corner t.succ → s.Adj k (s.place t.succ)) : False := by
  rcases h.cases with j | ⟨a', v, d, e⟩
  · obtain ⟨_, _, q, r⟩ := a j.start
    obtain ⟨_, _, w, y⟩ := b j.finish
    apply_fun Tick.i at q r w y
    simp at q r w y; omega
  let p : Plug := ⟨a', d⟩
  have u : p.Valid := v
  change t = p.leg at e
  subst t
  have f : s.Spot p.tip := g.terminal_spot u _
  rcases p.faces with ⟨j, _, r⟩|⟨j, r, _⟩
  · change (s.Corner (aft p.leg).tip → s.Adj k (s.place (aft p.leg).tip)) at b
    rw [r, outlet_tip, f.fixed] at b
    obtain ⟨l, y, _, q⟩ := b f.corner
    have m : Sits p.tip (aft l) := ⟨y.leg, y.finish, q⟩
    have w := g.loud_side u m y
    rw [j] at w; cases w
  · change (s.Corner (plus p.leg).tip → s.Adj (s.place (plus p.leg).tip) k) at a
    rw [r, outlet_tip, f.fixed] at a
    obtain ⟨l, y, q, _⟩ := a f.corner
    have m : Sits p.tip (plus l) := ⟨y.leg, y.start, q⟩
    have w := g.loud_side u m y
    rw [j] at w; cases w

end SetUp

lemma Sound.buffer (v : Sound n) (hx : SetDial x) (j : Mark n.tip) :
    Buffer (s.place n.tip) (n.event x) :=
  (hx.buffer j).spill ((v.close hx).mono (by drum []))

lemma Star.buffer {k : Hy Tick} (j : Star k) (hx : SetDial x) :
    Buffer k (center k x) := ⟨j, (hx.marked j.mark).1⟩

lemma Play.clear (h : Play t) (hx : SetDial x) {r : Hy ℝ} (hr : Ev (r ∈ stretch t x))
    {k : Hy Tick} (j : Star k) (d : Ev (s.place t ≠ k)) (e : Ev (s.place t.succ ≠ k)) :
    Ev (s.b^450 ≤ dist (waypoint t x r) (center k x)) := by
  by_contra f
  have u : Buffer k (waypoint t x r) :=
    (j.buffer hx).spill (Close.tighten (a := s.b^450) (by drum []) ((ev_not.mpr f).mono
      fun w => by rw [← dist_eq_norm]; exact (not_le.mp w).le))
  have c := ((h.flies hx).and hr).mono fun w => w.1.weaves w.2
  have a : Ev (s.Corner t → s.Adj (s.place t) k) :=
    ev_imp.mpr fun v => (h.sndPlus.buffer hx v).clear u d hx c.left
  have b : Ev (s.Corner t.succ → s.Adj k (s.place t.succ)) :=
    ev_imp.mpr fun v => u.clear (h.sndAft.buffer hx v) (e.mono Ne.symm) hx c.right
  obtain ⟨_, g, l, v, w⟩ := (ready.and (h.ev.and (a.and b))).exists
  exact g.no_between l v w

/-! ## Singling out steps -/

section
omit [Stock] [SiteCore] [Deal] [ChangeAPI]

lemma identified [Radio] [OnAir] {θ d : Hy ℝ} {z y : Hy (V 4)}
    {p : Hy (V 3)} (h : Fleeting θ z y) (dd : Ev (0 < d)) (hs : lag z y ≐ d)
    (w : Ev (Hit (M θ) Cyl.inside z p y)) :
    Ev (dir (serve (M θ) d z y).p = dir p) := by
  let q : Hy (V 3) := ‖p‖⁻¹ • p
  have a : Ev (Hit (M θ) Cyl.inside z q y ∧ dir q = dir p ∧ ‖q‖ = 1) := by
    filter_upwards [w] with i j
    have u := norm_pos_iff.mpr j.nz
    have v := inv_pos.mpr u
    dsimp only [q]
    exact ⟨j.smul v, dir_smul v _, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ u.ne']⟩
  have k : Ticket θ z (lag z y) q := ⟨h.tune, h.center, h.short, by ugrow [a.right.right]⟩
  have e : Ev (sp (y - z) = lag z y • wind (M θ) z (lag z y) q) := by
    filter_upwards [a.left] with i j
    have ht : z 0 + lag z y = y 0 := add_sub_cancel ..
    have ha : air (M θ) z (lag z y) q := by rw [air, ht]; exact j.1.lives
    rw [blown ha, fly, ht, j.2, sp_sub]
  exact ((h.hook dd hs k e).and a).mono fun v => v.1.2.trans v.2.2.1

lemma Close.normal {d : Hy ℝ} {e f : Hy Phase} (h : e ≋[d] f) (v : ‖e.2‖ ≐ 1)
    (k : d ≺ 1) : normed e ≋[d] normed f := by
  obtain ⟨p, b, r⟩ := near_app v
  exact h.fst.pair (h.snd.cd b (h.snd.near b k) (contDiffAt_dir r))

lemma fly_compare [Radio] [OnAir] {θ d r : Hy ℝ} {z y : Hy (V 4)} {p q : Hy (V 3)}
    (k : Ticket θ z (r - z 0) p) (hd : d ≺ 1) (hz : z ≋[d] y) (hp : p ≋[d] q) :
    ray (M θ) (z 0) (sp z, p) r ≋[d] ray (M θ) (y 0) (sp y, q) r := by
  simpa only [fly, add_sub_cancel] using
    fly_signal.close k hd .rfl hz ((Close.refl r).sub (hz.compV 0)) hp

lemma launch_same {p q : V 3} (e : dir p = dir q) (g u z r) :
    pRay g u (z, p) r = pRay g u (z, q) r := by
  have w : normed (z, p) = normed (z, q) := Prod.ext rfl e
  rw [← pRay_normed, w, pRay_normed]

end

def mid [UIdx] (t : Tick) (x : Param) := (time t x + time t.succ x) / 2

lemma Skip.single (j : Skip t) (hx : SetDial x)
    {z y : Hy (V 4)} {p : Hy (V 3)}
    (hz : center t x ≋[s.b^30000] z)
    (hy : center t.succ x ≋[s.b^30000] y)
    (w : Ev (Hit (M (pin x)) Cyl.inside z p y)) :
    Ev (mid t x ∈ Icc (z 0) (y 0) ∧
      dist (pRay (M (pin x)) (z 0) (sp z, p) (mid t x))
        (normed (route t x (mid t x))) ≤ s.b^25000) := by
  have d := j.span_size hx
  have a : Ev (mid t x - time t x = span t x / 2 ∧ time t.succ x - mid t x = span t x / 2) :=
    .of_forall (by intro; unfold mid span; constructor <;> ring)
  have mid1 : Ev (mid t x ∈ Icc (z 0) (y 0)) := by
    have dz : time t x - z 0 ≲ s.b^30000 := (hz.compV 0).val
    have dy : time t.succ x - y 0 ≲ s.b^30000 := (hy.compV 0).val
    have v : Ev (|time t x - z 0| ≤ span t x / 2 ∧ |time t.succ x - y 0| ≤ span t x / 2) := by
      drum [d, dz, dy]
    filter_upwards [v, a] with i h g
    constructor <;> linarith only [g.1, g.2, (abs_le.mp h.1).1, (abs_le.mp h.2).2]
  have vy : anvil t x ≋[s.b^30000] y := by
    apply Close.trans _ hy
    exact ((j.play.sndAft.close hx).congr
      (j.ev.mono fun v => aft_event v x) (.of_forall rfl)).mono (by drum [])
  have b := j.bay hx
  have c : Bay (pin x) t z y := ⟨hx.stress, j,
    (hz.symm.mono (by drum [])).trans b.start,
    (vy.symm.mono (by drum [])).trans b.finish⟩
  have l : Fleeting (pin x) z y := by
    refine ⟨hx.small, c.hop.center, near_zero_iff.mpr (by drum [c.length]), ?_⟩
    filter_upwards [mid1, w] with i u v
    exact ⟨u.1.trans u.2, p, v.1.lives, v.2⟩
  let q : Hy (V 3) := (feed (pin x) z y).p
  have m : Ev (dir q = dir p) := identified l c.hop.pos c.length.2 w
  have k : Ticket (pin x) (center t x) (mid t x - center t x 0) (rod t x).p := by
    refine ⟨hx.small, hx.central j.start, near_zero_iff.mpr ?_, (j.bright hx).p⟩
    change mid t x - time t x ≺ 1
    drum [d, a]
  have pq : (rod t x).p ≋[s.b^26000] q :=
    (b.hop.stable (by drum []) .rfl hz vy).snd.fst.spV.mono (by drum [])
  have close : route t x (mid t x) ≋[s.b^26000] ray (M (pin x)) (z 0) (sp z, q) (mid t x) :=
    (fly_compare k (by drum []) (hz.mono (by drum [])) pq).like (j.ev.mono fun v => by
      rw [route, Nib.phase, plus_event v, plus_p v]; rfl)
  have midst : Ev (mid t x ∈ stretch t x) :=
    (j.play.duration hx).mono fun v => by
      unfold mid; constructor <;> linarith only [v]
  have pn : normed (route t x (mid t x)) ≋[s.b^26000] pRay (M (pin x)) (z 0) (sp z, p) (mid t x) :=
    (close.normal (j.play.track hx midst) (by drum [])).trans (.of_eq (m.mono fun v => launch_same v ..))
  exact mid1.and (by drum [pn.symm.distB])

lemma SetDial.single (hx : SetDial x) {i k : Hy Tick} {u v : Hy ℝ} {e : Hy Phase}
    (a : Star i) (b : Star k) (ne : Ev (i ≠ k)) (le : Ev (u ≤ v))
    (tr : Ev (Through (M (pin x)) Player.arena u e v))
    (dz : Ev (dist (tx u e.1) (center i x) ≤ s.b^30000))
    (dy : Ev (dist (tx v (ray (M (pin x)) u e v).1) (center k x) ≤ s.b^30000)) :
    Ev (∃ t, s.Step t ∧ s.place t = i ∧ s.place t.succ = k ∧
      mid t x ∈ Icc u v ∧ dist (pRay (M (pin x)) u e (mid t x)) (normed (route t x (mid t x))) ≤ s.b^25000) := by
  let z : Hy (V 4) := tx u e.1
  let y : Hy (V 4) := tx v (ray (M (pin x)) u e v).1
  have w : Ev (Hit (M (pin x)) Cyl.inside z e.2 y) := by
    filter_upwards [tr] with n j
    dsimp only [z, y]
    rw [Hit, sp_tx, sp_tx]
    exact ⟨j.mono arena_inside, rfl⟩
  have hz : z ≋[s.b^30000] center i x :=
    Close.tighten .rfl (dz.mono fun w => by rwa [← dist_eq_norm])
  have hy : y ≋[s.b^30000] center k x :=
    Close.tighten .rfl (dy.mono fun w => by rwa [← dist_eq_norm])
  have c := ((a.buffer hx).spill (hz.mono (by drum []))).clear
    ((b.buffer hx).spill (hy.mono (by drum []))) ne hx
    ((le.and w).mono fun p => ⟨p.1, _, p.2⟩)
  obtain ⟨t, h⟩ := ev_exists.mp c
  have j : Skip t := h.left
  have p : Ev (center i x = center t x ∧ center k x = center t.succ x) := by
    filter_upwards [ready, h] with n g l
    rw [← l.2.1, ← l.2.2]
    exact ⟨g.center_place l.1.start.post x, g.center_place l.1.finish.post x⟩
  have q := j.single hx (hz.symm.congr p.left (.of_forall rfl)) (hy.symm.congr p.right (.of_forall rfl)) w
  filter_upwards [h, q] with n k r
  dsimp only [z, y] at r
  rw [sp_tx] at r
  exact ⟨t, k.1, k.2.1, k.2.2, r⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
