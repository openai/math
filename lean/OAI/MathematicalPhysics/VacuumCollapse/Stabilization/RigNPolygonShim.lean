module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop.RigNPolygonLottery
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

/-!
# Shimming and repairing the polygon

We introduce tiny spatial offsets at tips of steps (and the terminal
side of gate legs). Designed using uncorrected momenta but taking
the moving model clock into account, they will give the required delay
to high accuracy.

We apply the two-step repair at alternate corners. This handles
simultaneously:

* clearance perturbations,
* moving model metric,
* terminal motion,
* and the shims.

We get exactly joined legs between the offset ends, continuously in
all dials.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Branching.Rig.Shop
open SmoothBranching.Extensions Stabilization
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open _root_.Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped _root_.Matrix Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

def press (p : V 3) (a : ℝ) : V 3 := (a / (p ⬝ᵥ p)) • p

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ContinuousWithinAt.shThen {E F G : Type} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace G] {x : E} {s} {f : E → F} {g : F → G}
    (h : ContinuousWithinAt f s x) (k : ContinuousAt g (f x)) :
    ContinuousWithinAt (fun u => g (f u)) s x :=
  k.comp_continuousWithinAt h

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ContinuousWithinAt.shThenOn {E F G : Type} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace G] {x : E} {s} {t} {f : E → F} {g : F → G}
    (h : ContinuousWithinAt f s x) (k : ContinuousOn g t) (hx : x ∈ s) (e : MapsTo f s t) :
    ContinuousWithinAt (fun u => g (f u)) s x :=
  (k _ (e hx)).comp h e

lemma post_minus (a : ℝ) (x y) : post a (x - y) = post a x - y :=
  by rw [sub_eq_add_neg, post_add]; rfl

lemma dot_self_ne {p : V 3} (hp : p ≠ 0) : p ⬝ᵥ p ≠ 0 := by
  rw [← rad_sq]
  exact pow_ne_zero _ (rad_pos_iff.mpr hp).ne'

lemma dot_press {p} (hp : p ≠ 0) (a) : p ⬝ᵥ press p a = a := by
  rw [press, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (dot_self_ne hp)]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ContinuousWithinAt.shPress {f : Param → V 3} {g : Param → ℝ} {x}
    (h : ContinuousWithinAt f cube x) (j : ContinuousWithinAt g cube x) (k : f x ≠ 0) :
    ContinuousWithinAt (fun z => press (f z) (g z)) cube x :=
  (j.div (h.dotProduct h) (dot_self_ne k)).smul h

lemma press_size {p : Hy (V 3)} {a : Hy ℝ} (hp : ‖p‖ ≐ 1) (ha : a ≲ 1) :
    ‖press p a‖ ≲ 1 := by
  unfold press
  obtain ⟨v, hv, hne⟩ := near_app hp
  have hl : p ⬝ᵥ p ↝ₛ v ⬝ᵥ v := hv.map_nhds (continuousAt_id.dotProduct continuousAt_id)
  vgrow [hp, ha, hl.shA (dot_self_ne hne)]

lemma vector_ne {p : Hy (V 3)} (hp : ‖p‖ ≐ 1) : Ev (p ≠ 0) := by
  have h : Ev (‖p‖ ≠ 0) := by ugrow [hp]
  exact h.mono fun w => norm_ne_zero_iff.mp w

/-- Press balance is valid up to momentum and target frequency errors. -/
lemma press_pays {p q : Hy (V 3)} {u v a d : Hy ℝ}
    (hp : ‖p‖ ≐ 1) (hq : p ≋[d] q) (hu : u ≲ 1) (ha : a ≲ 1)
    (hv : u ≋[d] v) :
    q ⬝ᵥ press p (a * u) ≋[d] a * v := by
  have e : Ev (q ⬝ᵥ press p (a * u) - a * v =
      (q - p) ⬝ᵥ press p (a * u) + a * (u - v)) := (vector_ne hp).mono fun k => by
    rw [sub_dotProduct, dot_press k, mul_sub]
    abel
  have r : ‖press p (a * u)‖ ≲ 1 := press_size hp (by ugrow [ha, hu])
  exact Close.real.mpr (by ugrow [dot_est hq.symm.est r, hv.val, e, ha])

variable [Stock]

section
variable [UIdx]

/-- Offset unit at tips. -/
def scale := s.r * s.L / s.b^5

def offsetBy (v : V 3) := tx 0 (scale • v)

lemma offset_time v : offsetBy v 0 = 0 := rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ContinuousWithinAt.shOffset {f : Param → V 3} {x}
    (h : ContinuousWithinAt f cube x) :
    ContinuousWithinAt (fun z => offsetBy (f z)) cube x :=
  continuousWithinAt_const.tx (h.const_smul scale)

lemma delay_cont t : Continuous (fun x => delay s x t) := continuous_apply _

lemma SetUp.delay_echo (g : SetUp) t x d :
    delay s x (s.shift d t) = delay s x t := by simp only [delay, g.rep_shift]

/-! ## Gate shims -/

namespace Plug

variable (p : Plug) (x : Param)

def fare (z : V 4) := pitch (pin x) z (p.back x).2

/-- Frequency at past-labeled end (flight end) -/
def ticket (z : V 4) := if p.side = .past then 1 else p.fare x z

def shim := press (p.back x).2
  (p.sign * delay s x p.leg * p.ticket x (p.stop x))

def site := p.stop x - offsetBy (p.shim x)

lemma site_time : p.site x 0 = p.leave := by simp [site, offset_time, stop]

end Plug

end

lemma SetDial.delay {x : Hy Param} (h : SetDial x) (t : Hy Tick) :
    delay s x t ≲ 1 := by
  have e : Ev (|Mirror.Festival.delay s x t| ≤ 1) := h.mem.mono fun w => w _
  ugrow [e]

section
variable [SiteCore] [Deal]

lemma offset_size_bound {v : Hy (V 3)} (hv : ‖v‖ ≲ 1) :
    ‖offsetBy v‖ ≲ s.r / s.b^6 := by
  have c : scale • v ≋[s.r / s.b^6] 0 := Close.at_zero.mpr (by unfold scale; vdrum [hv])
  exact Close.at_zero.mp (((Close.refl 0).txV c).congr (.of_forall rfl) (.of_forall (by simp)))

lemma with_offset {v : Hy (V 3)} (hv : ‖v‖ ≲ 1) (x : Hy (V 4)) :
    x + offsetBy v ≋[s.b^2000] x := by
  have h : offsetBy v ≋[s.b^2000] 0 := Close.at_zero.mpr (by drum [offset_size_bound hv])
  exact h.like (.of_forall (by intro; abel))

lemma GoodKey.cont_pitch [UIdx] {x} (k : GoodKey (pin x))
    {z : Param → V 4} {p : Param → V 3}
    (hz : ContinuousWithinAt z cube x) (hp : ContinuousWithinAt p cube x)
    (g : Plumb (M (pin x) (z x))) (ne : p x ≠ 0) :
    ContinuousWithinAt (fun u => pitch (pin u) (z u) (p u)) cube x := by
  have a := pin_cont.continuousAt.continuousWithinAt.prodMk hz
  have b := a.shThen (k.cont_m _)
  have c := a.shThen (k.cont_z _)
  exact ((b.prodMk hp).prodMk c).shThen (pitch_map g.sliced ne _).continuousAt

lemma GoodKey.echo_pitch [UIdx] {x} (k : GoodKey (pin x)) (g : SetUp) (d : ℤ) z p :
    pitch (pin x) (post (d * s.P) z) p = pitch (pin x) z p := by
  rw [g.reprise, k.pitch_echo]

namespace SetUp

variable [UIdx] (g : SetUp) {x} (k : GoodKey (pin x))
include g k

lemma shim_echo (p : Plug) d : (p.shift d).shim x = p.shim x := by
  simp only [Plug.shim, Plug.ticket, Plug.fare, Plug.leg_shift, g.delay_echo,
    Plug.stop_shift, k.echo_pitch g]
  rfl

lemma site_echo (p : Plug) d :
    (p.shift d).site x = post (d * s.P) (p.site x) := by
  rw [Plug.site, Plug.site, Plug.stop_shift, g.shim_echo k, post_minus]

end SetUp

namespace Fits

variable {p : Hy Plug} (h : Fits p) {x : Hy Param} (hx : SetDial x)
include h hx

lemma ticket : p.ticket x (p.stop x) ≲ 1 := by
  have q : p.fare x (p.stop x) ≐ 1 :=
    ((h.stop hx).pitch_good hx.small (h.back_mass hx)).1
  by_cases e : Ev (p.side = .past)
  · have f : Ev (p.ticket x (p.stop x) = 1) := e.mono fun b => ite_eq_left b
    ugrow [f]
  · have f : Ev (p.ticket x (p.stop x) = p.fare x (p.stop x)) :=
      (ev_not.mpr e).mono fun b => ite_eq_right b
    ugrow [f, q]

omit h [SiteCore] [Deal] in
lemma sign_cost : p.sign * delay s x p.leg ≲ 1 := by
  obtain ⟨_, he, _⟩ := signNear p
  ugrow [hx.delay p.leg, he.shR]

lemma shim_size : ‖p.shim x‖ ≲ 1 :=
  press_size (h.back_mass hx) (by ugrow [h.ticket hx, sign_cost (p := p) hx])

lemma site_stop : p.site x ≋[s.b^2000] p.stop x :=
  (with_offset (h.shim_size hx) (p.stop x)).symm.like
    (.of_forall (by intro; rw [Plug.site]; abel))

lemma site_seed [ChangeAPI] : p.site x ≋[s.b^2000] seed p.tip := by
  apply ((h.site_stop hx).trans (h.swing_stop hx)).trans
  apply Close.of_eq
  filter_upwards [ready, draw.ev, h.valid] with i r d v using (r.stage_tip d _ v).symm

lemma fare : Ev (p.fare x (p.site x) ∈ Icc band⁻¹ band) := h.freq hx (by drum [h.site_stop hx])

lemma site_center : Central (p.site x) :=
  (h.stop hx).close (h.site_stop hx).symm (by drum [])

lemma pays :
    (p.back x).2 ⬝ᵥ p.shim x ≋[s.b^60] p.sign * delay s x p.leg * p.ticket x (p.site x) := by
  apply press_pays (h.back_mass hx) .rfl (h.ticket hx) (sign_cost hx)
  by_cases e : Ev (p.side = .past)
  · exact .of_eq (e.mono fun b => by simp only [Plug.ticket, ite_eq_left b])
  · have w := (h.stop hx).pitch_close hx.small (h.back_mass hx) (by drum [])
      (h.site_stop hx).symm .rfl
    apply (w.mono (by drum [])).like
    exact (ev_not.mpr e).mono fun b => by simp [Plug.ticket, b, Plug.fare]

lemma cont_shim [ChangeAPI] : Ev (ContinuousWithinAt p.shim cube x) := by
  filter_upwards [h.cont_back hx, hx.key, (h.stop hx).plumb_at hx.small,
    vector_ne (h.back_mass hx)] with i c k g ne
  unfold Plug.shim
  apply c.snd.shPress ((continuousWithinAt_const.mul
    (delay_cont _).continuousAt.continuousWithinAt).mul _) ne
  unfold Plug.ticket
  split
  · exact continuousWithinAt_const
  · exact k.cont_pitch (continuousWithinAt_const.tx c.fst) c.snd g ne

lemma cont_site [ChangeAPI] : Ev (ContinuousWithinAt p.site cube x) := by
  filter_upwards [h.cont_back hx, h.cont_shim hx] with i c v
  exact (continuousWithinAt_const.tx c.fst).sub v.shOffset

end Fits
end

/-! ## Short steps and the alternate-corner repair -/

section
variable [UIdx]

def price (t : Tick) (x : Param) := pitch (pin x) (warp t.succ) (draft t).q

def shim (t : Tick) (x : Param) := press (draft t).q (delay s x t * price t x)

def bump (t : Tick) (x : Param) := offsetBy (shim t x)

open Classical in
/-- Center before odd-corner repair -/
def peg (t : Tick) (x : Param) :=
  if Ended (s.place t) then (socketKey (s.place t)).site x else seed t

def raised (t : Tick) (x : Param) := peg t.succ x + bump t x

def patch (t : Tick) (x : Param) :=
  (spindle t).patch (M (pin x)) (peg t.pred x) (raised t.pred x) (peg t x) (raised t x)

def stud (t : Tick) (x : Param) :=
  if Even t.i then peg t x else peg t x + patch t x

open Classical in
def center (t : Tick) (x : Param) :=
  if s.Corner t then stud t x else (socketKey t).start x

def anvil (t : Tick) (x : Param) := center t.succ x + bump t x

def rod (t : Tick) (x : Param) :=
  feed (pin x) (center t x) (anvil t x)

lemma bump_time t x : bump t x 0 = 0 := rfl

lemma anvil_time t x : anvil t x 0 = center t.succ x 0 := by simp [anvil, bump_time]

variable {t : Tick}

lemma peg_seed (h : ¬Ended (s.place t)) x : peg t x = seed t := ite_eq_right h

lemma peg_site {p : Plug} (e : s.place t = p.tip) (v : p.Valid) x : peg t x = p.site x := by
  rw [peg, ite_eq_left (show Ended _ from ⟨p, v, e⟩), e, tip_key]

lemma gate_center (p : Plug) x : center p.gatePost x = p.start x := by
  rw [center, ite_eq_right (show ¬s.Corner p.gatePost from s.not_corner_gate _ _), gate_key]

lemma center_stud (h : s.Corner t) x : center t x = stud t x := ite_eq_left h

lemma center_even (h : s.Corner t) (e : Even t.i) x : center t x = peg t x := by
  rw [center_stud h, stud, ite_eq_left e]

lemma center_odd (h : s.Corner t) (e : ¬Even t.i) x : center t x = peg t x + patch t x := by
  rw [center_stud h, stud, ite_eq_right e]

def OddMark (t : Tick) := s.Corner t ∧ ¬Even t.i

def Taut (t : Tick) (x : Param) :=
  (spindle t).Ready (pin x) (peg t.pred x) (raised t.pred x) (peg t x) (raised t x)

def Tight (x : Param) := ∀ t, OddMark t → Taut t x

namespace SetUp

variable (g : SetUp)
include g

lemma odd_steps (h : OddMark t) : s.Step t.pred ∧ s.Step t := by
  have hs := g.place_spot h.1
  rw [g.place_of_odd (Int.not_even_iff_odd.mp h.2)] at hs
  have halt : ¬Ended t := fun v => h.2 (g.ended_even v)
  exact ⟨g.step_sits (g.sits_minus hs) halt, g.step_sits (g.sits_plus hs) halt⟩

lemma terminal_site (p : Plug) (v : p.Valid) x : center p.tip x = p.site x := by
  have h : s.Spot p.tip := g.terminal_spot v _
  rw [center_even h.corner (g.ended_even ⟨p, v, rfl⟩), peg_site h.fixed v]

omit g in
lemma zero_center {j} (a : j ∈ s.c.nodes) x : center ⟨.cy j, 0⟩ x = seed ⟨.cy j, 0⟩ := by
  have h := (s.spot_cy (i := 0)).mpr a
  rw [center_even h.corner Even.zero, peg_seed]
  rw [h.fixed]
  exact fun v => v.not_cycle (by simp)

lemma seed_place t : seed (s.place t) = seed t := g.stage_place ..

lemma peg_place t x : peg (s.place t) x = peg t x := by
  rw [peg, peg, s.place_place, g.seed_place]

lemma stud_place t x : stud (s.place t) x = stud t x := by
  by_cases e : Even t.i
  · simp [stud, e, g.peg_place]
  · rw [g.place_of_odd (Int.not_even_iff_odd.mp e)]

lemma center_place (a : s.Post t) x : center (s.place t) x = center t x := by
  rcases a.cases with h|⟨_, _, _, rfl⟩
  · rw [center_stud h, center_stud (g.place_spot h).corner, g.stud_place]
  · rw [g.place_gate]

end SetUp

lemma Tight.late_step {x} (h : Tight x) (j : s.Step t) :
    late (M (pin x)) unit (center t x) (anvil t x) = 0 := by
  have e : Even t.succ.i ↔ ¬ Even t.i := Int.even_add_one
  by_cases a : Even t.i
  · have f : ¬Even t.succ.i := by simp [a]
    rw [center_even j.start a, anvil, center_odd j.finish f, add_right_comm]
    have u := Winch.Ready.exact_pair (h t.succ ⟨j.finish, f⟩)
    rw [Tick.pred_succ] at u
    unfold patch
    rw [Tick.pred_succ]
    exact u.1
  · rw [center_odd j.start a, anvil, center_even j.finish (e.mpr a)]
    exact (Winch.Ready.exact_pair (h t ⟨j.start, a⟩)).2

end

variable [SiteCore] [Deal]

/-- Pointwise conditions for echo identities -/
structure Chime [UIdx] (x : Param) : Prop extends setup : SetUp where
  key : GoodKey (pin x)
  draw : Proper (call lot)

lemma SetDial.chime [ChangeAPI] {x : Hy Param} (h : SetDial x) : Ev (Chime x) := by
  filter_upwards [ready, h.key, draw.ev] with i g k d using ⟨g, k, d⟩

omit [SiteCore] [Deal] in
lemma SetUp.shift_even [UIdx] (g : SetUp) t d :
    Even (s.shift d t).i ↔ Even t.i := by
  change Even (t.i + d * s.N) ↔ _
  rw [Int.even_add, iff_true_intro (g.N_even.mul_left d), iff_true]

namespace Chime

variable [UIdx] {x} (c : Chime x)
include c

lemma peg_echo t d : peg (s.shift d t) x = post (d * s.P) (peg t x) := by
  by_cases a : Ended (s.place t)
  · obtain ⟨p, v, e⟩ := a
    have e' : s.place (s.shift d t) = (p.shift d).tip := by rw [p.tip_shift, s.place_shift, e]
    rw [peg_site e v, peg_site e' v, c.site_echo c.key]
  · have a' : ¬Ended (s.place (s.shift d t)) := by rwa [s.place_shift, ended_shift]
    rw [peg_seed a, peg_seed a']
    exact c.point_echo c.draw t d

lemma shim_shift t d : shim (s.shift d t) x = shim t x := by
  simp only [shim, price, c.draft_echo, Score.succ_shift, c.warp_echo, c.delay_echo, c.key.echo_pitch c.setup]

lemma raised_echo t d : raised (s.shift d t) x = post (d * s.P) (raised t x) := by
  simp only [raised, bump, Score.succ_shift, c.peg_echo, c.shim_shift]
  rw [post_add]

lemma patch_echo t d : patch (s.shift d t) x = patch t x := by
  simp only [patch, c.spindle_echo, Score.pred_shift, c.peg_echo, c.raised_echo]
  rw [← Winch.patch_shift, c.key.echo c.setup]

lemma stud_echo t d : stud (s.shift d t) x = post (d * s.P) (stud t x) := by
  simp only [stud, c.shift_even, c.peg_echo, c.patch_echo]
  split
  · rfl
  · rw [post_add]

lemma center_echo {t} (h : s.Post t) d : center (s.shift d t) x = post (d * s.P) (center t x) := by
  rcases h.cases with j|⟨a, _, b, rfl⟩
  · rw [center_stud j, center_stud ((s.corner_shift ..).mpr j), c.stud_echo]
  · change center (s.shift d (Plug.mk a b).gatePost) x = post _ (center (Plug.mk a b).gatePost x)
    rw [← Plug.gatePost_shift, gate_center, gate_center, Plug.start_shift]

lemma rod_echo {t} (h : s.Step t) d : rod (s.shift d t) x = rod t x := by
  simp only [rod, anvil, bump, c.shim_shift, s.succ_shift, c.center_echo h.start.post,
    c.center_echo h.finish.post]
  rw [← post_add, c.feed_echo c.key]

end Chime

variable {t : Hy Tick} {x : Hy Param}

namespace Skip

variable (j : Skip t) (hx : SetDial x)
include j hx

lemma cost : price t x ≐ 1 :=
  (j.finish.center.pitch_good hx.small j.nominal.bright.q).1

lemma shim_size : ‖shim t x‖ ≲ 1 :=
  press_size j.nominal.bright.q (by ugrow [hx.delay t, j.cost hx])

lemma cont_shim : Ev (ContinuousWithinAt (shim t) cube x) := by
  filter_upwards [j.finish.center.plumb_at hx.small, hx.key,
    vector_ne j.nominal.bright.q] with i g k ne
  exact continuousWithinAt_const.shPress ((delay_cont t).continuousAt.continuousWithinAt.mul
    (k.cont_pitch continuousWithinAt_const continuousWithinAt_const g ne)) ne

end Skip

variable [ChangeAPI]

namespace SetDial

variable (hx : SetDial x)
include hx

lemma pegged (t : Hy Tick) :
    peg t x ≋[s.b^2000] seed t ∧ Ev (ContinuousWithinAt (peg t) cube x) := by
  by_cases a : Ev (Ended (s.place t))
  · unfold Ended at a
    obtain ⟨p, h, e⟩ := (ev_exists.mp a).imp fun _ => ev_and.mp
    have j : Fits p := h
    have w : Ev (p.site = peg t) := by
      filter_upwards [h, e] with i v r using (funext (peg_site r v)).symm
    constructor
    · apply (j.site_seed hx).congr (w.mono fun z => congrFun z _)
      filter_upwards [ready, e] with i g r
      rw [← r, g.seed_place]
    · filter_upwards [w, j.cont_site hx] with i q k
      rwa [← q]
  constructor
  · exact .of_eq ((ev_not.mpr a).mono fun h => peg_seed h _)
  · filter_upwards [ev_not.mpr a] with i h
    rw [funext (peg_seed h)]
    exact continuousWithinAt_const

lemma raised_close (j : Skip t) : raised t x ≋[s.b^2000] seed t.succ :=
  (with_offset (j.shim_size hx) _).trans (hx.pegged t.succ).1

lemma cont_raised (j : Skip t) : Ev (ContinuousWithinAt (raised t) cube x) := by
  filter_upwards [(hx.pegged t.succ).2, j.cont_shim hx] with i a b using a.add b.shOffset

lemma strung (j : Skip t) : Strung (pin x) t (peg t x) (raised t x) :=
  (draw.strung hx.stress j).change ((hx.pegged t).1.symm.mono (by drum []))
    ((hx.raised_close j).symm.mono (by drum []))

end SetDial

omit [ChangeAPI] in
lemma skips (a : Ev (OddMark t)) : Skip t.pred ∧ Skip t :=
  ev_and.mp ((ready.and a).mono fun p => p.1.odd_steps p.2)

namespace SetDial

variable (hx : SetDial x)
include hx

lemma couple (a : Ev (OddMark t)) :
    Couple (pin x) t (peg t.pred x) (raised t.pred x) (peg t x) (raised t x) :=
  ⟨hx.strung (skips a).1, hx.strung (skips a).2⟩

lemma tight : Ev (Tight x) := by
  ship (k j)
  exact (hx.couple j).repair.ready

end SetDial

lemma tight : Ev (∀ u ∈ cube, Tight u) := by
  ship (u hu)
  exact SetDial.tight hu

namespace SetDial

variable (hx : SetDial x)
include hx

lemma cont_patch (a : Ev (OddMark t)) : Ev (ContinuousWithinAt (patch t) cube x) := by
  filter_upwards [hx.mem, Shop.tight, a, (hx.pegged t.pred).2, hx.cont_raised (skips a).1,
    (hx.pegged t).2, hx.cont_raised (skips a).2] with i v h k c d e f
  have cp := pin_cont.continuousAt.continuousWithinAt.prodMk (c.prodMk (d.prodMk (e.prodMk f)))
  exact cp.shThenOn (spindle t).continuous_patch v (fun u hu => h u hu t k)

lemma marked (h : Mark t) :
    center t x ≋[s.b^120] seed t ∧ Ev (ContinuousWithinAt (center t) cube x) := by
  have w := (hx.pegged t).1.mono (e := s.b^120) (by drum [])
  by_cases e : Ev (Even t.i)
  · constructor
    · exact (.of_eq ((h.ev.and e).mono fun v => center_even v.1 v.2 _) : center t x ≋[s.b^120] peg t x).trans w
    · filter_upwards [h.ev, e, (hx.pegged t).2] with i v k c
      rwa [funext (center_even v k)]
  have a : Ev (OddMark t) := h.ev.and (ev_not.mpr e)
  constructor
  · apply Close.trans _ w
    have v : patch t x ≋[s.b^120] 0 :=
      Close.at_zero.mpr ((hx.couple a).fixes_small.trans (by drum []))
    exact v.like (a.mono fun q => by rw [center_odd q.1 q.2]; abel)
  · filter_upwards [a, (hx.pegged t).2, hx.cont_patch a] with i v c d
    rw [funext (center_odd v.1 v.2)]
    exact c.add d

lemma cont_center (h : Peg t) : Ev (ContinuousWithinAt (center t) cube x) := by
  rcases h.cases with j | ⟨p, f, e⟩
  · exact (hx.marked j).2
  filter_upwards [e, f.cont_seat, hx.mem] with i v c u
  rw [v, funext (gate_center _)]
  exact continuousWithinAt_const.tx (c _ u).fst

lemma buffer (h : Mark t) : Buffer (s.place t) (center t x) :=
  ⟨h.star, (hx.marked h).1.trans (.of_eq (ready.mono fun g => (g.seed_place _).symm))⟩

lemma warp (h : Mark t) : center t x ≋[s.b^75] Shop.warp t :=
  warp_snug (hx.buffer h).warp

lemma inset (h : Mark t) : Inset t (center t x) := h.lands (hx.warp h)

lemma central (h : Mark t) : Central (center t x) := (hx.inset h).center

end SetDial

lemma seed_zero {j : Hy Node} (a : Ev (j ∈ s.c.nodes)) (x : Hy Param) :
    Ev (center ⟨.cy j, 0⟩ x 0 = 0) := by
  have e : Ev (seed ⟨.cy j, 0⟩ 0 = 0) := draw.beat_zero a
  filter_upwards [a, e] with i v w
  rwa [SetUp.zero_center v]

/-! ## Step flight -/

def time [UIdx] (t : Tick) (x : Param) := center t x 0

def span [UIdx] (t : Tick) (x : Param) := time t.succ x - time t x

omit [SiteCore] [Deal] [ChangeAPI] in
lemma lag_anvil [UIdx] t x : lag (center t x) (anvil t x) = span t x := by
  rw [lag, anvil_time]
  rfl

namespace Skip

variable (j : Skip t) (hx : SetDial x)
include j hx

omit [ChangeAPI] in
lemma shift_end : anvil t x ≋[s.b^2000] center t.succ x :=
  with_offset (j.shim_size hx) _

lemma bay : Bay (pin x) t (center t x) (anvil t x) :=
  ⟨hx.stress, j, hx.warp j.start, ((j.shift_end hx).mono (by drum [])).trans (hx.warp j.finish)⟩

lemma bright : Bright (rod t x) := (j.bay hx).bright

lemma span_size : Ev (0 < span t x) ∧ span t x ≐ unit := by
  simpa only [lag_anvil] using (j.bay hx).length

lemma cont_rod : Ev (ContinuousWithinAt (rod t) cube x) := by
  filter_upwards [sail_signal.smooth (j.bay hx).hop.ticket, hx.cont_center j.start.peg,
    hx.cont_center j.finish.peg, j.cont_shim hx] with i hi c d e
  have h : ContinuousWithinAt (anvil t) cube x := d.add e.shOffset
  have v : ContinuousWithinAt (fun z => throwV unit (center t z) (anvil t z)) cube x :=
    (h.sub c).sp.const_smul unit⁻¹
  exact (pin_cont.continuousAt.continuousWithinAt.prodMk
    (c.prodMk ((continuousWithinAt_const (b := unit)).prodMk v))).shThen hi.continuousAt

lemma pays :
    (rod t x).q ⬝ᵥ shim t x ≋[s.b^60] delay s x t * pitch (pin x) (center t.succ x) (rod t x).q := by
  have c : (draft t).q ≋[s.b^60] (rod t x).q :=
    (j.bay hx).stable.symm.snd.snd.spV.mono (by drum [])
  have he := j.finish.center.pitch_close hx.small j.nominal.bright.q (by drum [])
    ((hx.warp j.finish).symm.mono (by drum [])) c
  exact press_pays j.nominal.bright.q c (by ugrow [j.cost hx]) (hx.delay t) he

lemma on_time : Ev (late (M (pin x)) unit (center t x) (anvil t x) = 0) :=
  (hx.tight.and j.ev).mono fun p => p.1.late_step p.2

lemma strung : Strung (pin x) t (center t x) (center t.succ x) := by
  have h : Strung (pin x) t (center t x) (anvil t x) := ⟨j.bay hx, by drum [j.on_time hx]⟩
  exact h.change .rfl ((j.shift_end hx).mono (by drum []))

lemma solves : Ev ((rod t x).Solves (M (pin x)) (center t x) (anvil t x)) :=
  (j.bay hx).hop.solves (j.on_time hx)

end Skip

section

omit [Stock] [SiteCore] [Deal] [ChangeAPI]

lemma Central.pit {z : Hy (V 4)} (h : Central z) : Ev (z ∈ Rig.pit) :=
  h.rad_sp.mem (ge_mem_nhds (by norm_num : (0 : ℝ)<0.113))

lemma solves_land {g z y} {f : Stroke} (h : f.Solves g z y) :
    land g z (lag z y) f.p = y ∧ (fly g z (lag z y) f.p).2 = f.q := by
  simp [land, fly, lag, add_sub_cancel, h.exit]

end

section
omit [ChangeAPI]
variable {θ : Hy ℝ} {z y : Hy (V 4)} (b : Bay θ t z y)
include b

lemma Bay.ticket : Ticket θ z (lag z y) (feed θ z y).p :=
  ⟨b.stress.near, b.hop.center, near_zero_iff.mpr (by drum [b.length]), b.bright.p⟩

lemma Bay.track {u : Hy ℝ} (hu : Ev (u ∈ Icc (z 0) (y 0))) :
    ‖(ray (M θ) (z 0) (sp z, (feed θ z y).p) u).2‖ ≐ 1 := by
  have c : Ticket θ z (u - z 0) (feed θ z y).p := by
    have e : Ev (0 ≤ u - z 0 ∧ u - z 0 ≤ lag z y) :=
      hu.mono fun k => ⟨sub_nonneg.mpr k.1, sub_le_sub_right k.2 _⟩
    exact ⟨b.stress.near, b.hop.center, near_zero_iff.mpr (by drum [b.length, e]), b.bright.p⟩
  simpa [fly] using c.land_weight

variable (e : Ev (late (M θ) unit z y = 0))
include e

lemma Bay.hit : Ev (Hit (M θ) pit z (feed θ z y).p y) := by
  filter_upwards [b.ticket.hit (U := pit) (fun _ h => h.pit), b.hop.solves e] with i h j
  change (feed θ z y).Solves _ _ _ at j
  rwa [(solves_land j).1] at h

lemma Bay.fee :
    pitch θ y (feed θ z y).q ≋[unit * s.ρ] pitch θ z (feed θ z y).p := by
  apply ((b.ticket.pitch_stable b.length.1).mono _).like
  · exact (b.hop.solves e).mono fun j => by
      change (feed θ z y).Solves _ _ _ at j
      rw [(solves_land j).1, (solves_land j).2]
  · drum [b.length, (b.skip.start.lands b.start).color]

end

lemma Skip.fee (j : Skip t) (hx : SetDial x) :
    pitch (pin x) (center t.succ x) (rod t x).q ≋[unit * s.ρ] pitch (pin x) (center t x) (rod t x).p :=
  ((hx.central j.finish).pitch_close hx.small (j.bright hx).q (by drum [])
    ((j.shift_end hx).symm.mono (by drum [])) .rfl).trans ((j.bay hx).fee (j.on_time hx))

/-! ## Times and separation -/

omit [SiteCore] [Deal] [ChangeAPI] in
lemma gate_time [UIdx] (p : Plug) x : time p.gatePost x = p.enter := by
  rw [time, gate_center]
  rfl

omit [SiteCore] [Deal] [ChangeAPI] in
lemma SetUp.terminal_time [UIdx] (g : SetUp) {p : Plug} (v : p.Valid) x :
    time p.tip x = p.leave := by rw [time, g.terminal_site _ v, p.site_time]

omit [ChangeAPI] in
lemma Fits.center_tick {p : Hy Plug} (h : Fits p) (x : Hy Param) :
    Ev (center p.tip x = p.site x) ∧ Ev (time p.tip x = p.leave) :=
  ev_and.mp ((ready.and h.valid).mono fun q =>
    ⟨q.1.terminal_site _ q.2 x, q.1.terminal_time q.2 x⟩)

lemma SetDial.anchor_time (hx : SetDial x) (h : Peg t) : time t x ≋[s.b^75] anchor t := by
  rcases h.cases with j | ⟨p, _, e⟩
  · exact ((hx.warp j).compV 0).trans (.of_eq (j.ev.mono fun v => (anchor_mark v).symm))
  · exact .of_eq (e.mono fun v => by rw [v, gate_time, gate_anchor])

section
variable [UIdx]

structure Measured (x : Param) : Prop extends chime : Chime x where
  span {t : Tick} : s.Step t → 0 < Shop.span t x
  zero {j} : j ∈ s.c.nodes → time ⟨.cy j, 0⟩ x = 0
  bars {t : Tick} : s.Post t → |time t x - s.tap t.i| ≤ s.H

section
omit [SiteCore] [Deal] [ChangeAPI]

lemma step_of_lt {t k} (h : s.Corner t) (j : s.Corner k) (e : t.row = k.row) (d : t.i < k.i) :
    s.Step t ∧ s.Step k.pred := by
  obtain ⟨r, i⟩ := t
  obtain ⟨r', i'⟩ := k
  cases e
  cases r
  · exact ⟨h, h⟩
  · simp only [Tick.pred_mk, Score.Corner, Score.Step] at *
    exact ⟨⟨h.1, h.2.1, by omega⟩, ⟨h.1, by omega, by omega⟩⟩

namespace Measured

variable {x : Param} (m : Measured x)
include m

lemma lt_of_lt {t k} (h : s.Corner t) (j : s.Corner k) (e : t.row = k.row) (d : t.i < k.i) :
    time t x < time k x := by
  have p := (step_of_lt h j e d).1
  have w := sub_pos.mp (m.span p)
  by_cases u : t.succ.i < k.i
  · exact w.trans (lt_of_lt p.finish j e u)
  · have : t.succ = k := Tick.ext e (by rw [Tick.succ_i] at u ⊢; omega)
    rwa [this] at w
termination_by (k.i - t.i).toNat
decreasing_by simp; omega

end Measured
end

omit [ChangeAPI]

lemma Chime.time_echo {x} (c : Chime x) {t} (p : s.Post t) d :
    time (s.shift d t) x = time t x + d * s.P := by rw [time, c.center_echo p, post_time]; rfl

lemma Measured.here {x} (m : Measured x) {t} (p : s.Post t) (h : s.Here t) :
    time t x ∈ Ico 0 s.P := by
  obtain ⟨r, i⟩ := t
  match r with
  | .path .. => exact m.path_in p (by simp) h (m.bars p)
  | .cy j =>
    have a (i) : s.Corner ⟨.cy j, i⟩ := p
    rw [← show time ⟨.cy j, 0⟩ x = 0 from m.zero p]
    constructor
    · have v : 0 ≤ i := h.1
      rcases v.eq_or_lt with e|e
      · rw [e]
      · exact (m.lt_of_lt (a 0) (a i) rfl e).le
    · have w := m.time_echo (a 0).post 1
      rw [m.zero p] at w
      have u : time ⟨.cy j, s.N⟩ x = s.P := by simpa [Score.shift] using w
      rw [← u]
      exact m.lt_of_lt (a i) (a _) rfl h.2

end

namespace SetDial

variable (hx : SetDial x)
include hx

lemma measured : Ev (Measured x) := by
  have a : Ev (∀ t, s.Step t → 0 < span t x) := by
    ship (t h)
    exact (Skip.span_size h hx).1
  have b : Ev (∀ j ∈ s.c.nodes, time ⟨.cy j, 0⟩ x = 0) := by
    ship (j h)
    exact seed_zero h x
  have d : Ev (∀ t, s.Post t → |time t x - s.tap t.i| ≤ s.H) := by
    ship (t h)
    exact under_bar (((hx.anchor_time h).mono (by drum [])).trans (anchor_timing h))
  filter_upwards [hx.chime, a, b, d] with i c h j k using ⟨c, h _, j _, k _⟩

variable {k : Hy Tick}

lemma separate (h : Mark t) (p : Peg k) (e : center t x ≋[s.b^120] center k x) :
    Ev (s.place t = s.place k) := by
  rcases p.cases with j|⟨l, v, d⟩
  · exact (hx.buffer h).disjoint ((hx.buffer j).spill e)
  · exfalso
    apply (hx.buffer h).gate_sep v
    exact (e.compV 0).trans (.of_eq (d.mono fun q => by rw [q]; exact gate_time ..))

lemma sep (h : Mark t) (p : Peg k) (d : Ev (s.place t ≠ s.place k)) :
    Ev (s.b^400 ≤ dist (center t x) (center k x)) := by
  by_contra e
  apply (ev_not.mp d)
  apply hx.separate h p
  exact Close.tighten (a := s.b ^ 400) (by drum []) ((ev_not.mpr e).mono fun v => by
    rw [← dist_eq_norm]; exact (not_le.mp v).le)

end SetDial

end Branching.Rig.Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
