module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathLayoutBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Layout

/-!
# From score to stencil

* Lift the vertices
* Steering: a simultaneous solution of the linearized detuning problem
* Detuning: first-order separation and sibling clearance
* Provides `Layout.API`

See `Layout.Band` (playlist, score, PRS IV.B pointer).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open Ultra.Extensions

/-!
# Lift the vertices

Make an exact-contact layout from the axis one. Move the two vertices in each
slot a little backward and forward along their rays. The lifts are strictly
timelike ordered, and contacts are unaffected.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

/-! ## Launch independence -/

/-- The same through-ray (we record only positional information and labels). -/
structure Same (g : Fabric) (b : Bool) (u v : Sky) : Prop where
  rim (d) : cross g b d u radius = cross g b d v radius
  pos {d t} : cross g b d u radius ≤ t → (sky g b d u t).1 = (sky g b d v t).1
  label (d) : stamp g d (bud g b d u) = stamp g d (bud g b d v)
variable {n p : ℕ} {g : Fabric} {b d : Bool} {u v : Sky} {t s r : ℝ}

namespace Same
variable (h : Same g b u v)
include h

theorem symm : Same g b v u where
  rim d := (h.rim d).symm
  pos r := (h.pos (by rwa [h.rim])).symm
  label d := (h.label d).symm

theorem trans {w} (k : Same g b v w) : Same g b u w where
  rim d := (h.rim d).trans (k.rim d)
  pos r := (h.pos r).trans (k.pos (by rwa [← h.rim]))
  label d := (h.label d).trans (k.label d)

theorem meet {c u' v'} (k : Same g c u' v') (hm : Meet g b c d u u' t) :
    Meet g b c d v v' t where
  left := by rw [← h.rim]; exact hm.left
  right := by rw [← k.rim]; exact hm.right
  eq := by rw [← h.pos hm.left, ← k.pos hm.right, hm.eq]

theorem safe [BasinAPI] [ChangeAPI] [RayAPI] [LabelAPI]
    (c : Course n p g) (hu : Safe g b u) (hv : OK g b v) :
    Safe g b v := by
  have U := hu.toOK.air c.toBasic
  have W := hv.air c.toBasic
  rw [W.safe_iff c]
  rintro (_ | d)
  · rintro ⟨t, a⟩
    have ht : cross g b b u radius ≤ t := (h.rim b).trans_le a.after
    exact hu.avoids t ht ((h.pos ht).trans a.eq)
  · rw [← W.stamp_fault c d 0, ← h.label, U.stamp_fault c]
    exact (U.safe_iff c).mp hu _

end Same

theorem turn_dilate : turnSky (u.dilate r) = (turnSky u).dilate r := by
  simp [turnSky, Sky.dilate, Sky.t]

theorem same_dilate [LabelAPI] (hr : 0 < r) : Same g b u (u.dilate r) := by
  have hb (d) : bud g b d (u.dilate r) = (bud g b d u).dilate r := by
    unfold bud
    split_ifs <;> simp only [turn_dilate, seat_dilate hr]
  refine ⟨?_, ?_, ?_⟩
  · intro d
    unfold cross
    split_ifs <;> simp only [turn_dilate, pass_dilate hr, awayPass_dilate hr]
  · intro d t _
    rw [sky_bud, sky_bud, hb, home_dilate hr, turn_dilate]
    rfl
  · intro d
    rw [hb]
    ext
    simp [stamp, labelAt, label_rescale _ _ _ _ hr]

theorem Air.same [BasinAPI] [RayAPI] [LabelAPI] (U : Air n p g b u)
    (ht : cross g b b u radius ≤ t) (e : v = sky g b b u t) (hv : OK g b v) :
    Same g b u v := by
  have K := (hv.air U.toBasic).start
  have hl := (U.homeGoes ht).livesTo
  have he : turnSky v = home g b (turnSky u) (-t) := by rw [e, sky_home]; simp
  have hk {s} (hs : runs g b (turnSky u) s) :
      home g b (turnSky v) s = home g b (turnSky u) s := by
    rw [he]
    exact hl.comp hs
  have eq {r} (hr : r ∈ collar) : pass g b (turnSky u) r = pass g b (turnSky v) r := by
    have h := U.start.crossed hr
    have k : runs g b (turnSky v) (pass g b (turnSky u) r) := by
      rw [he]; exact hl.changeStart h.run
    exact (K.crossed hr).eq k |>.mp (by rw [hk h.run]; exact h.rad)
  have q : seat g b (turnSky u) = seat g b (turnSky v) := by
    rw [seat, seat, ← eq enter_mem, hk (U.start.crossed enter_mem).run]
  have cases' (d : Bool) : d = b ∨ d = !b := by cases d <;> cases b <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro d
    rcases cases' d with (rfl | rfl)
    · rw [cross_home, cross_home, eq radius_mem]
    · rw [cross_away, cross_away, awayPass_radius, awayPass_radius, q]
  · intro d s hs
    rcases cases' d with (rfl | rfl)
    · rw [sky_home, sky_home, hk (U.homeGoes hs).livesTo]
    · rw [sky_away, sky_away, away, away, q]
  · intro d
    rcases cases' d with (rfl | rfl)
    · simp only [bud, ite_true, he]
      exact (U.stamp_home U.start.hd hl).symm
    · simp [bud, q]

/-! ## Node port (raw momentum) -/

/-- Can launch the node's through-ray. It's also the ray of its raw port
(`a.ray`, without the launch normalization), up to scale. We'll work with raw ports
for computing achieved impact, so we can vary the initial sky linearly. -/
structure Aboard (g : Fabric) (b : Bool) (a : Node) : Prop where
  valid : a.Valid (gout b g)
  track : Track g b (sp a.event)

theorem SafeNode.aboard {a} (h : SafeNode g b a) : Aboard g b a :=
  ⟨h.valid, h.track⟩

namespace Aboard
variable {a : Node} (h : Aboard g b a)
include h

theorem port : OK g b a.ray := ⟨h.track, h.valid.p_ne⟩

variable (c : Course n p g)
include c

theorem launch_scale : ∃ r > 0, launch g b a = Sky.dilate r a.ray := by
  have hs := sliced_disk c.toBasic b (h.track.inside c.toBasic)
  have ht := rad_pos_iff.mpr (tip_ne hs h.valid.p_ne)
  exact ⟨_, inv_pos.mpr ht, launch_eq hs h.valid⟩

theorem ok : OK g b (launch g b a) := by
  obtain ⟨r, hr, e⟩ := h.launch_scale c
  rw [e]
  exact ⟨h.track, smul_ne_zero hr.ne' h.valid.p_ne⟩

theorem same [LabelAPI] : Same g b a.ray (launch g b a) := by
  obtain ⟨_, hr, e⟩ := h.launch_scale c
  rw [e]
  exact same_dilate hr

theorem here (s) : Layout.here g b a s = (sky g b b a.ray s).1 := by
  obtain ⟨_, hr, e⟩ := h.launch_scale c
  rw [Layout.here, e, sky_home, sky_home, turn_dilate, home_dilate hr, turn_dilate]
  rfl

end Aboard

/-! ## Infinitesimal slide -/

theorem Air.together (U : Air n p g b u) (W : Air n p g b v)
    (he : u.1 = v.1) (hn : ¬ Linked u v) :
    (Cone.ofSlice (gout b g u.1)).time (tangent g b u + tangent g b v) := by
  have hs := sliced_disk U.toBasic b (U.track.inside U.toBasic)
  by_contra h
  apply heading_angle hs U.ne W.ne he hn
  exact hs.good.sameRay_of_not_time_add (tang_causal hs U.ne)
    (by unfold heading; rw [← he]; exact tang_causal hs W.ne) h

theorem Air.dv_time [BasinAPI] [ChangeAPI] (U : Air n p g b u)
    (ht : cross g b d u radius ≤ t) (r) :
    (fderiv ℝ (viz g b d) (u, t) (0, r)).1 = r • tangent g d (sky g b d u t) := by
  have hd := ((U.diff_viz ht).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))).unique (U.deriv_sky ht)
  rw [show ((0, r) : Sky × ℝ) = r • (0, 1) by simp, map_smul, hd]
  rfl

end Flight

namespace Flight.Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric}
  {b d : Bool} {u : Sky} {v : Hy Sky} {s : ℝ} {t : Hy ℝ} (U : Wake k n p f g b v u)
include U
variable [BasinAPI] [ChangeAPI]

theorem slide_time (hs : cross g b d u radius ≤ s)
    {K t' : Hy ℝ} {r} (h : SpanD K t t' s r) :
    Near (𝓝 (r • tangent g d (sky g b d u s)))
      (K • ((sky f b d v t').1 - (sky f b d v t).1)) := by
  rw [← U.fly.dv_time hs]
  exact (((SpanD.refl _ U.hv).prod h).map (U.vizC hs)).scaled.fst

variable {ε : Hy ℝ} (he : Near (𝓝[>] 0) ε)
include he

theorem nudge (r : ℝ) :
    Near (𝓝 (r • tangent g b u)) (ε⁻¹ • ((sky f b b v (v.t + r * ε)).1 - v.1)) := by
  have ht : SpanD ε⁻¹ v.t (v.t + r * ε) u.t r :=
    ⟨U.hv.sky_t, by simpa using U.hv.sky_t.add ((Near.const r).mul he.of_within),
      (Near.const r).congr (by
        filter_upwards [he.mem_of_within] with i hi
        have h := ne_of_gt (show 0 < ε from hi)
        rw [smul_eq_mul, add_sub_cancel_left]; field_simp)⟩
  simpa only [sky_vertex] using U.slide_time (U.fly.before radius_mem).le ht

theorem nudged (r : ℝ) : Near (𝓝 u) (sky f b b v (v.t + r * ε)) := by
  have ht : Near (𝓝 u.t) (v.t + r * ε) := by
    simpa using U.hv.sky_t.add ((Near.const r).mul he.of_within)
  simpa only [sky_vertex] using U.sky_near (U.fly.before radius_mem).le ht

variable [RayAPI] [LabelAPI] [LensAPI] [TransferAPI] [GentleTransferAPI]

/-- Lifts backward and forward along two rays through a vertex are strictly ordered.
The first-order displacement, the sum of distinct directions, is timelike. -/
theorem toe {z : Sky} {w : Hy Sky} (W : Wake k n p f g b w z)
    (hv : Ev (v.1 = w.1)) (hn : ¬Linked u z) :
    Ev (Earlier f b (sky f b b v (v.t + -1 * ε)).1 (sky f b b w (w.t + 1 * ε)).1) := by
  have hx := U.hv.fst.eq_of_eq W.hv.fst hv
  have ha := (W.nudge he 1).sub (U.nudge he (-1))
  rw [one_smul, neg_one_smul, sub_neg_eq_add, add_comm] at ha
  refine (U.tiptoe U.fly.track (U.nudged he (-1)).fst
    (hx.symm ▸ (W.nudged he 1).fst) (U.fly.together W.fly hx hn) ha ?_).mono Chord.earlier
  filter_upwards [he.mem_of_within, hv] with i hi eq
  refine ⟨ε, hi, ?_⟩
  rw [← smul_sub, eq, sub_sub_sub_cancel_right, smul_inv_smul₀
    (ne_of_gt (show 0 < ε from hi))]

end Flight.Wake

open scoped unitInterval

namespace Layout
open Flight

/-! ## Uniform chronology -/

def ByTag (g : Fabric) (F : UnitID → Node) (i j : UnitID) : Prop :=
  i.origin = j.origin → i.toTag < j.toTag → Earlier g i.origin (F i).event (F j).event

def InOrder (n : ℕ) (g : Fabric) (F : UnitID → Node) : Prop :=
  ∀ (i j : UnitID), i.Active n → j.Active n → ByTag g F i j

theorem tag_offset (i j : UnitID) {p : ℕ} (hp : 0 < p) :
    ∃ l : ℤ, i.toTag < (j.shift (l * p)).toTag := by
  let l := max (i.slot - j.slot + 1) 0
  have : l ≤ l * p := le_mul_of_one_le_right (le_max_right ..) (by exact_mod_cast hp)
  refine ⟨l, Tag.lt_iff.mpr (.inl ?_)⟩
  rw [UnitID.shift_toTag, Tag.shift_slot]
  omega

theorem in_order {n m p : ℕ} {g : Hy Fabric} {F : Hy (UnitID → Node)}
    (hp : 0 < p) (hc : Ev (Course m p g)) (hr : Ev (Repeat n p F))
    (near : ∀ i j : UnitID, i.Active n → j.Active n → Ev (ByTag g F i j)) :
    Ev (InOrder n g F) := by
  have H : Ev (∀ i j : UnitID, i.Active n → j.Active n → i.slot ≤ j.slot →
      ByTag g F i j) := by
    refine echo_two hp ?_ ?_
    · filter_upwards [hc, hr] with t c r i j hi hj o l e h
      rw [r hi, r hj]
      exact (day c l).earlier (o e (by simpa using h))
    · intro i j hi hj
      refine ev_forall.mpr fun l => ev_imp.mpr fun hl => ?_
      rcases int_choice hl with ⟨q, _, eq⟩ | hu
      · filter_upwards [eq, near i (j.shift (q * p)) hi hj] with t e h
        rwa [e]
      · obtain ⟨q, hq⟩ := tag_offset i j hp
        filter_upwards [near i (j.shift (q * p)) hi hj, hu.ev (eventually_ge_atTop q), hr]
          with t h le r e _
        have c := h e hq
        rw [r hj] at c ⊢
        exact c.later (echo_mono p le)
  filter_upwards [H] with t h i j hi hj e lt
  refine h i j hi hj ?_ e lt
  rcases Tag.lt_iff.mp lt with o | ⟨o, _⟩ <;> exact o.le

/-! ## Lifting -/

def rayOf (m : Mark) (a : Road) : Cards Sky := fun n s i =>
  launch (a.raw n s) i.origin (m.node n s i)

/-- Our exact-contact layout with extra assurances: the short contacts are on
tracks and we have disjointness for all unrelated pairs, in both chambers. -/
structure Strung (k : ℕ) (a : Road) (m : Mark) (δ : ℕ → ℝ) : Prop
    extends Tour k a, m.OK a δ where
  short_track (n s) {i : UnitID} : i.Active n → i.half = false →
    Track (a.raw n s) i.origin (sp (here (a.raw n s) i.origin (m.node n s i) (m.time n s i)))
  apart (n s) {i j : UnitID} : i.Active n → j.Active n → Apart i j →
    DisjointRay (a.raw n s) i.origin j.origin (rayOf m a n s i) (rayOf m a n s j)

def stepSign (i : UnitID) : ℝ := if i.half then 1 else -1

def stride (u : Cards Sky) (n : ℕ) (s : I) (ε : ℝ) (i : UnitID) : ℝ :=
  (u n s i).t + stepSign i * ε

def lifted (a : Road) (u : Cards Sky) (n : ℕ) (s : I) (ε : ℝ) (i : UnitID) : Node :=
  fixNode (sky (a.raw n s) i.origin i.origin (u n s i) (stride u n s ε i))

structure Rise (a : Road) (u : Cards Sky) (n : ℕ) (s : I) (δ ε : ℝ) (i : UnitID) : Prop where
  reach : cross (a.raw n s) i.origin i.origin (u n s i) radius ≤ stride u n s ε i
  aboard : Aboard (a.raw n s) i.origin (lifted a u n s ε i)
  slot : InSlot i (lifted a u n s ε i)
  small : rad (sp (lifted a u n s ε i).event) < δ

end Layout

namespace Flight

theorem InSlot.echo {i x} (h : InSlot i x) (l : ℤ) :
    InSlot (i.shift l) (x.shift (shift l)) := by
  simpa [InSlot, Node.time, Node.event, Node.shift, Cyl.shift_add] using h

theorem InSlot.near {i x} (h : InSlot i x) {y : Hy Node} (hy : Near (𝓝 x) y) :
    Ev (InSlot i y) := by
  have c : Continuous (fun x : Node => x.time - shift i.slot) := by
    unfold Node.time Node.event
    fun_prop
  exact hy.ev (c.continuousAt.eventually (isOpen_Ioo.mem_nhds h))

theorem Day.aboard {n p g T b x} (D : Day n p g T) (h : Aboard g b x) :
    Aboard g b (x.shift T) :=
  ⟨(D.twin ..).valid h.valid, by simpa [Node.shift, Node.event] using h.track⟩

namespace Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI]

theorem aboard {b x} (h : Aboard g b x) {y : Hy Node} (hy : Near (𝓝 x) y) :
    Ev (Aboard f b y) := by
  have P : Pointed k n p f g b y x := ⟨H, h.track, h.valid.p_ne, hy⟩
  filter_upwards [P.valid h.valid, H.track h.track hy.fst.space] with _ using Aboard.mk

end Halcyon
end Flight

namespace Layout
open Flight

namespace Score
variable {k n : ℕ} {a : Road} {s : I} {i j : UnitID} {u : Cards Sky} {t : Cards ℝ}
  (S : Score k a u t)
include S

theorem air (s) (hi : i.Active n) :
    Air (k + n) (a.pitch n) (a.raw n s) i.origin (u n s i) :=
  (S.safe n s hi).toOK.air (S.course n s).toBasic

set_option backward.isDefEq.respectTransparency.types false in
theorem stride_echo (s ε) (hi : i.Active n) (l : ℤ) :
    stride u n s ε (i.shift (l * a.pitch n)) = stride u n s ε i + shift (l * a.pitch n) := by
  simp [stride, S.sky_match.echo n s hi, stepSign, Road.pitch, add_right_comm]

variable [BasinAPI]

theorem lift_echo (n s ε) : Repeat n (a.pitch n) (lifted a u n s ε) := by
  intro i hi l
  rw [lifted, S.stride_echo _ _ hi, S.sky_match.echo n s hi, UnitID.shift_origin,
    (S.day n s l).viz (S.safe n s hi).toOK, fix_shift]
  rfl

theorem rise_echo (hi : i.Active n) {δ ε} (r : Rise a u n s δ ε i) (l : ℤ) :
    Rise a u n s δ ε (i.shift (l * a.pitch n)) := by
  constructor
  · rw [S.stride_echo _ _ hi, S.sky_match.echo n s hi, UnitID.shift_origin,
      (S.day n s l).cut (S.safe n s hi).toOK _ radius_mem]
    exact add_le_add_left r.reach _
  · rw [S.lift_echo n s ε hi]
    exact (S.day n s l).aboard r.aboard
  · rw [S.lift_echo n s ε hi]
    exact r.slot.echo _
  · rw [S.lift_echo n s ε hi]
    simpa [Node.shift, Node.event] using r.small

variable {s' : Hy I} (hs : Near (𝓝 s) s')
include hs

omit [BasinAPI] in
theorem wake (hi : i.Active n) :
    Wake (k + n) (k + n) (a.pitch n) (a.raw n s') (a.raw n s) i.origin (u n s' i) (u n s i) :=
  (S.calm n hs).wake (S.air s hi).toOK
    ((S.sky_match.cont n hi).continuousAt.tendsto.comp hs)

variable [ChangeAPI] {ε : Hy ℝ} (he : Near (𝓝[>] 0) ε)
include he

theorem lifted_near (hi : i.Active n) : Near (𝓝 (fixNode (u n s i))) (lifted a u n s' ε i) :=
  ((S.wake hs hi).nudged he (stepSign i)).fixNode

variable [RayAPI] [TransferAPI] [GentleTransferAPI] [LensAPI] [LabelAPI]

theorem rise {δ} (hd : 0 < δ) (hi : i.Active n) :
    Ev (Rise a u n s' δ ε i) := by
  have U := S.wake hs hi
  have hb := S.lifted_near hs he hi
  have hw : Near (𝓝 (u n s i).t) (stride u n s' ε i) := by
    simpa [stride] using U.hv.sky_t.add ((Near.const (stepSign i)).mul he.of_within)
  have hr := (U.rim i.origin).eventually_lt hw (U.fly.before radius_mem)
  have ha := U.aboard ⟨S.valid n s hi, U.fly.track⟩ hb
  have hm : InSlot i (fixNode (u n s i)) := by
    unfold InSlot Node.time Node.event fixNode
    rw [S.event n s hi]
    exact clock_slot i
  have hz : Near (𝓝 0) (rad (sp (lifted a u n s' ε i).event)) := by
    simpa only [fixNode, S.event n s hi, sp_tx, rad_zero] using!
      continuous_rad.continuousAt.tendsto.comp hb.fst.space
  filter_upwards [hr, ha, hm.near hb, hz.ev (gt_mem_nhds hd)] with _ r a m z
  exact ⟨r.le, a, m, z⟩

theorem order_pair (hi : i.Active n) (hj : j.Active n) (e : i.origin = j.origin)
    (lt : i.toTag < j.toTag) :
    Ev (Earlier (a.raw n s') i.origin (lifted a u n s' ε i).event (lifted a u n s' ε j).event) := by
  have U := S.wake hs hi
  rcases clock_lt lt with h | ⟨h, ha, hj'⟩
  · refine U.earlier (x := (u n s i).1) (y := (u n s j).1) ?_
      (S.lifted_near hs he hi).fst (S.lifted_near hs he hj).fst
    rw [S.event n s hi, S.event n s hj]
    exact U.model.axis_order _ h
  have hb : j.half = true := by rw [← hj', Tag.succ_half, ha]; rfl
  have W := S.wake hs hj
  unfold lifted stride stepSign
  rw [← e] at W ⊢
  simp only [ha, hb, Bool.false_eq_true, ite_false, ite_true]
  refine U.toe he W (Ev.of_forall ?_) ?_
  · intro; rw [S.event _ _ hi, S.event _ _ hj, h]
  · rw [← S.sky_single n s (i := i.succ) (j := j) hi ⟨e, hj'⟩]
    exact (S.short n s hi ha).2

omit he hs in
theorem resolution (n) {δ} (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ s, (∀ i : UnitID, i.Active n → Rise a u n s δ ε i) ∧
      InOrder n (a.raw n s) (lifted a u n s ε) := by
  refine eventually_iff_near.mpr fun ε he => ev_forall.mpr fun s' => ?_
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_near (x := s') (Ev.of_forall (mem_univ _))
  apply Ev.and
  · exact echo_one (a.schedule.pos n) (.of_forall fun _ _ hi r => S.rise_echo hi r)
      fun _ hi => S.rise hs he hd hi
  refine in_order (a.schedule.pos n) (Ev.of_forall (S.course n s'))
    (Ev.of_forall (fun hi => S.lift_echo _ _ _ hi)) ?_
  intro i j hi hj
  exact ev_imp.mpr fun e => ev_imp.mpr fun l =>
    S.order_pair hs he hi hj (eventually_const.mp e) (eventually_const.mp l)

end Score

def impose (a : Road) (u : Cards Sky) (t : Cards ℝ) (f : ℕ → I → ℝ) : Mark :=
  ⟨fun n s => lifted a u n s (f n s), t⟩

structure Level (k : ℕ) (a : Road) (u : Cards Sky) (t : Cards ℝ) (δ : ℕ → ℝ)
    (f : ℕ → I → ℝ) : Prop extends Score k a u t where
  dial (n) : Continuous (f n)
  seam (n) : f n 1 = f (n + 1) 0
  rise (n s) {i : UnitID} : i.Active n → Rise a u n s (δ n) (f n s) i
  order (n s) : InOrder n (a.raw n s) (lifted a u n s (f n s))

namespace Level
variable {k n : ℕ} {a : Road} {s : I} {i j : UnitID} {u : Cards Sky} {t : Cards ℝ}
  {δ : ℕ → ℝ} {f : ℕ → I → ℝ} (L : Level k a u t δ f)
include L
variable [BasinAPI] [ChangeAPI]

theorem node_match : Cards.Match (impose a u t f).node a.schedule Node.shift where
  cont n i hi := by
    refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_near.mpr fun s' hs => ?_
    have U := L.wake hs hi
    have h : Near (𝓝 (stride u n s (f n s) i)) (stride u n s' (f n s') i) :=
      U.hv.sky_t.add ((Near.const _).mul ((L.dial n).continuousAt.tendsto.comp hs))
    exact (U.sky_near (L.rise n s hi).reach h).fixNode
  join n i hi := by
    dsimp only [impose, lifted, stride]
    rw [L.join, L.sky_match.join n hi, L.seam]
  echo n s i hi := L.lift_echo _ _ _ hi

variable [RayAPI] [LabelAPI]

omit [ChangeAPI] in
theorem same (s) (hi : i.Active n) :
    Same (a.raw n s) i.origin (u n s i) (rayOf (impose a u t f) a n s i) :=
  ((L.air s hi).same (L.rise n s hi).reach (v := (lifted a u n s (f n s) i).ray)
    rfl (L.rise n s hi).aboard.port).trans ((L.rise n s hi).aboard.same (L.course n s))

omit [ChangeAPI] in
theorem disjoint (s) (hi : i.Active n) (hj : j.Active n) (h : Apart i j) :
    DisjointRay (a.raw n s) i.origin j.origin
      (rayOf (impose a u t f) a n s i) (rayOf (impose a u t f) a n s j) :=
  fun d t m => L.apart n s hi hj h d t ((L.same s hi).symm.meet (L.same s hj).symm m)

theorem strung : Strung k a (impose a u t f) δ where
  toTour := L.toTour
  apart _ s := L.disjoint s
  short_track n s i hi hf := by
    have ht : t n s i = (u n s i).t := by
      rw [(L.short n s hi hf).1, Sky.t, L.event n s hi]
      rfl
    have e := (L.same s hi).pos (d := i.origin) (L.hit n s hi).left
    rw [show (sky (a.raw n s) i.origin i.origin (u n s i) (t n s i)) = u n s i by
      rw [ht, sky_vertex]] at e
    have h := (L.safe n s hi).track
    rw [e] at h
    exact h
  node_match := L.node_match
  node_single := by
    intro n s i j hi h
    dsimp only [impose, lifted, stride, stepSign]
    rw [h.2, h.1, L.sky_single n s hi h]
  time_match := L.time_match
  time_single := L.time_single
  node n s i hi :=
    ⟨(L.rise n s hi).aboard.valid, (L.same s hi).safe (L.course n s) (L.safe n s hi)
      ((L.rise n s hi).aboard.ok (L.course n s))⟩
  slot n s _ hi := (L.rise n s hi).slot
  small n s _ hi := (L.rise n s hi).small
  earlier n s _ _ hi hj := L.order n s _ _ hi hj
  hit n s i hi :=
    (L.same s hi).meet (L.same s (i := i.succ) hi) (L.hit n s hi)
  miss n s i j hi hj e lt ne := by
    have h := L.disjoint s hi hj (fun _ => ⟨lt, ne⟩)
    unfold rayOf at h
    rw [← e] at h
    exact h i.origin

end Level

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI]

theorem Score.mark {k a u t} (S : Score k a u t) (δ) (hd : ∀ n, 0 < δ n) :
    ∃ m, Strung k a m δ := by
  obtain ⟨f, c, j, r⟩ := knob fun n => S.resolution n (hd n)
  have L : Level k a u t δ f :=
    ⟨S, c, j, fun n s i => ((r n s).2 s).1 i, fun n s => ((r n s).2 s).2⟩
  exact ⟨_, L.strung⟩

end Layout
end PRS
end

/-!
# Steering

Perturb one ray of each duet, to prescribe both impacts.
-/

section
namespace PRS
open Flight.Extensions
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

open ContinuousLinearMap

/-- Position reached at a fixed home clock; derivative with respect to sky launch data. -/
def reachD (g : Fabric) (b : Bool) (u : Sky) (t : ℝ) : Sky →L[ℝ] V 4 :=
  fst ℝ _ _ ∘L (fderiv ℝ (viz g b b) (u, t)) ∘L inl ℝ _ _

variable {n p : ℕ} {g : Fabric} {b d : Bool} {u v : Sky} {t s r : ℝ}

namespace Air
variable (U : Air n p g b u)
include U
variable [BasinAPI] [ChangeAPI]

@[elab_without_expected_type]
theorem chain {a : ℝ → Sky} {t : ℝ → ℝ} {w r} (ha : HasDerivAt a w 0)
    (ht : HasDerivAt t r 0) (e : a 0 = u) (h : cross g b b u radius ≤ t 0) :
    HasDerivAt (fun s => sky g b b (a s) (t s))
      (fderiv ℝ (viz g b b) (u, t 0) (w, r)) 0 := by
  subst u
  have h0 := ha.prodMk ht
  have d := (U.diff_viz h).hasFDerivAt.comp_hasDerivAt 0 h0
  exact d

theorem reach_d {a : ℝ → Sky} {w : Sky} (ha : HasDerivAt a w 0)
    (e : a 0 = u) (ht : cross g b b u radius ≤ t) :
    HasDerivAt (fun s => (sky g b b (a s) t).1) (reachD g b u t w) 0 := by
  have hd := (U.chain ha (hasDerivAt_const _ t) e ht).leftPartD
  exact hd

theorem reach_clock (ht : cross g b b u radius ≤ t) (w) :
    reachD g b u t w 0 = 0 := by
  obtain ⟨a, e, ha⟩ := curve u w
  have h := hasDerivAt_pi.mp (U.reach_d ha e ht) 0
  apply h.unique
  exact (hasDerivAt_const _ t).congr_of_eventuallyEq (.of_forall fun _ => sky_t ..)

theorem local_reach (w) :
    reachD g b u u.t w + w.t • tangent g b u = w.1 := by
  obtain ⟨a, rfl, ha⟩ := curve u w
  have ht : HasDerivAt (fun s => (a s).t) w.t 0 := hasDerivAt_pi.mp ha.leftPartD 0
  have hs := (U.before radius_mem).le
  have hd := (U.chain ha ht rfl hs).leftPartD
  have hd' := hd.unique (ha.leftPartD.congr_of_eventuallyEq
    (.of_forall fun _ => congrArg Prod.fst sky_vertex))
  rw [show (w, w.t) = (w, 0) + (0, w.t) by simp, map_add, Prod.fst_add,
    U.dv_time hs, sky_vertex] at hd'
  exact hd'

end Air

/-- Impact plane at a sky. -/
structure Transect (g : Fabric) (b : Bool) (u : Sky) (P : V 4 →L[ℝ] V 2) : Prop where
  onto : Function.Surjective P
  kill : P (tangent g b u) = 0
  ker (x) : P x = 0 → x 0 = 0 → u.cov (gout b g) ⬝ᵥ x = 0 → x = 0

variable {P Q : V 4 →L[ℝ] V 2}

private def covL (c : V 4) : V 4 →ₗ[ℝ] ℝ where
  toFun x := c ⬝ᵥ x
  map_add' := dotProduct_add c
  map_smul' _ _ := dotProduct_smul ..

private theorem frame_ker {u v c : V 4} (ho : Function.Surjective P)
    (hu : P u = 0) (hv : P v = 0) (ut : u 0 = 1)
    (cu : c ⬝ᵥ u = 0) (cv : c ⬝ᵥ v ≠ 0) (x) (hx : P x = 0) (xt : x 0 = 0) (cx : c ⬝ᵥ x = 0) :
    x = 0 := by
  let M := (P.toLinearMap.prod (covL c)).prod (LinearMap.proj 0)
  suffices h : Function.Surjective M by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [V])).mpr h
    rw [map_zero]
    exact Prod.ext (Prod.ext hx cx) xt
  rintro ⟨⟨a, d⟩, t⟩
  obtain ⟨y, hy⟩ := ho a
  let r := (d - c ⬝ᵥ y) / (c ⬝ᵥ v)
  let z := y + r • v
  refine ⟨z + (t - z 0) • u, ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change P _ = a
    simp [z, hy, hv, hu]
  · change c ⬝ᵥ _ = d
    simp [z, r, dotProduct_add, dotProduct_smul, cu, div_mul_cancel₀ _ cv]
  · change z 0 + (t - z 0) * u 0 = t
    rw [ut, mul_one, add_sub_cancel]

theorem transect (hs : Sliced (gout b g u.1)) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0)
    (he : u.1 = v.1) (hne : tangent g b u ≠ tangent g b v)
    (ho : Function.Surjective P) (ku : P (tangent g b u) = 0) (kv : P (tangent g b v) = 0) :
    Transect g b u P := by
  refine ⟨ho, ku, frame_ker ho ku kv rfl ?_ ?_⟩
  · rw [Sky.cov, wav_dot hs hu]
    exact mul_eq_zero_of_right _ (tang_null hs hu)
  · refine (cov_heading hs hu hv he ?_).ne'
    intro hl
    apply hne
    rw [tangent, tangent, ← he, (vel_eq_iff hs hu hv).mpr hl.dir]

namespace Air
variable (U : Air n p g b u)
include U
variable [BasinAPI] [ChangeAPI]

/-- Varying launch momentum covers the impact plane at a noninitial point:
if impact projection vanishes, ray-phase orthogonality shows the reached
event has zero first variation (`Transect.ker`), then lens rank leaves
only momentum scaling. -/
theorem vertical (ht : cross g b b u radius ≤ t) (hne : t ≠ u.t)
    (hp : Transect g b (sky g b b u t) P) (a : V 2) :
    ∃ v, P (reachD g b u t (0, v)) = a := by
  obtain ⟨i, hi⟩ : ∃ i, u.2 i ≠ 0 := by
    by_contra! h
    exact U.ne (funext h)
  let M := ((P ∘L reachD g b u t ∘L inr ℝ _ _).toLinearMap.prod (LinearMap.proj i))
  suffices h : Function.Surjective M by
    obtain ⟨v, hv⟩ := h (a, 0)
    have e := congrArg Prod.fst hv
    exact ⟨v, e⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [V]),
    injective_iff_map_eq_zero]
  intro w h
  have k : reachD g b u t (0, w) = 0 := by
    have e := congrArg Prod.fst h
    refine hp.ker _ e (U.reach_clock ht _) ?_
    simpa using! U.dot ht ((0, w), 0)
  have kw : beamD g b b u t w = 0 := by
    change sp (reachD g b u t (0, w)) = 0
    rw [k]; rfl
  obtain ⟨r, rfl⟩ := U.not_blind ht (fun _ => hne) kw
  have e := congrArg Prod.snd h
  change r * u.2 i = 0 at e
  rw [(mul_eq_zero.mp e).resolve_right hi, zero_smul]

theorem double_start (ht : cross g b b u radius ≤ t) (hne : t ≠ u.t)
    (hp : Transect g b u P) (hq : Transect g b (sky g b b u t) Q)
    (a d : V 2) :
    ∃ w, P (reachD g b u u.t w) = a ∧ Q (reachD g b u t w) = d := by
  obtain ⟨x, hx⟩ := hp.onto a
  obtain ⟨y, hy⟩ := U.vertical ht hne hq (d - Q (reachD g b u t (x, 0)))
  let w : Sky := (x, 0) + (0, y)
  refine ⟨w, ?_, ?_⟩
  · have e := congrArg P (U.local_reach w)
    rw [map_add, map_smul, hp.kill, smul_zero, add_zero] at e
    simpa [w, hx] using e
  · rw [show w = _ from rfl, map_add, map_add, hy, add_sub_cancel]

omit [ChangeAPI] in
theorem reseed_ev (hs : cross g b b u radius ≤ s) (ht : cross g b b u radius ≤ t) :
    ∀ᶠ v in 𝓝 u, sky g b b (sky g b b v s) t = sky g b b v t := by
  have ev {r} (hr : cross g b b u radius ≤ r) : ∀ᶠ v in 𝓝 u, runs g b (turnSky v) (-r) :=
    (turnL.continuous.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds).eventually
      (U.homeGoes hr).livesTo.eventually
  filter_upwards [ev hs, ev ht] with v vs vt
  rw [sky_home, sky_home, sky_home]
  rw [show ∀ x, turnSky (turnSky x) = x by simp]
  exact congrArg turnSky (vs.comp vt)

theorem reseed_D (hs : cross g b b u radius ≤ s) (ht : cross g b b u radius ≤ t)
    (U' : Air n p g b (sky g b b u s)) (hr : cross g b b (sky g b b u s) radius ≤ t) (w) :
    reachD g b (sky g b b u s) t (fderiv ℝ (viz g b b) (u, s) (w, 0)) = reachD g b u t w := by
  obtain ⟨a, rfl, ha⟩ := curve u w
  have h := U.chain ha (hasDerivAt_const _ s) rfl hs
  exact (U'.reach_d h rfl hr).unique ((U.reach_d ha rfl ht).congr_of_eventuallyEq (by
    filter_upwards [ha.continuousAt.eventually (U.reseed_ev hs ht)] with x hx
    exact congrArg Prod.fst hx))

/-- Surjectivity for impacts at two contacts. Relaunch at the short contact
(still on a track). There, vary vertex position to prescribe the first impact,
then momentum to prescribe the second. Carry back this variation to perturb
the sky at the original vertex. -/
theorem double [RayAPI] [LabelAPI] (hs : cross g b b u radius ≤ s)
    (ht : cross g b b u radius ≤ t) (hne : t ≠ s)
    (hok : OK g b (sky g b b u s))
    (hp : Transect g b (sky g b b u s) P) (hq : Transect g b (sky g b b u t) Q)
    (a d : V 2) :
    ∃ w, P (reachD g b u s w) = a ∧ Q (reachD g b u t w) = d := by
  let v := sky g b b u s
  have V' : Air n p g b v := hok.air U.toBasic
  have vt : v.t = s := sky_t ..
  have rim : cross g b b u radius = cross g b b v radius := (U.same hs rfl hok).rim _
  have comp {r} (hr : cross g b b u radius ≤ r) :
      sky g b b v r = sky g b b u r := (U.reseed_ev hs hr).self_of_nhds
  have l := (U.before radius_mem).le
  have key : sky g b b v u.t = u := (comp l).trans sky_vertex
  obtain ⟨w, h1, h2⟩ := V'.double_start (rim ▸ ht) (vt.symm ▸ hne)
    hp (Q := Q) (by rw [comp ht]; exact hq) a d
  have k {r} (hr : cross g b b u radius ≤ r) :=
    V'.reseed_D (rim ▸ l) (rim ▸ hr) (by rw [key]; exact U) (by rw [key]; exact hr) w
  simp only [key] at k
  rw [vt] at h1
  exact ⟨_, by rw [k hs, h1], by rw [k ht, h2]⟩

end Air

theorem Day.reach {T} (D : Day n p g T) (b u t) :
    reachD g b (u.shift T) (t + T) = reachD g b u t := by
  let h : Sky := (tx T 0, 0)
  have e (x : Sky) : x + h = x.shift T := by cases x; simp [h, Sky.shift]
  have m : (fun y => Flight.viz g b b (y + (h, T))) =
      fun y => Flight.viz g b b y + h := by
    apply funext
    rintro ⟨x, s⟩
    change sky g b b (x + h) (s + T) = sky g b b x s + h
    rw [e, e, sky_home, sky_home, turn_shift, neg_add, D.neg.echo.home_eq, turn_shift, neg_neg]
  unfold reachD
  rw [← e, show (u + h, t + T) = (u, t) + (h, T) from rfl,
      ← fderiv_comp_add_right, m, fderiv_add_const]

end Flight

namespace Flight.Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric}
  {b d : Bool} {u : Sky} {v : Hy Sky} {s : ℝ} {t : Hy ℝ} (U : Wake k n p f g b v u)
include U

theorem reach [BasinAPI] [ChangeAPI] (hs : cross g b b u radius ≤ s) (ht : Near (𝓝 s) t) :
    Near (𝓝 (reachD g b u s)) (reachD f b v t) := by
  have h := ((U.vizC hs).fderiv_right (m := 0) (by simp)).near (U.hv.prodMk ht)
  open ContinuousLinearMap in
  have c : Continuous fun x : Sky × ℝ →L[ℝ] Sky =>
      fst ℝ _ _ ∘L x ∘L inl ℝ _ _ := by fun_prop
  exact c.continuousAt.tendsto.comp h

end Flight.Wake

namespace Layout

/-! ## A continuous solution operator -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open Module ContinuousLinearMap

/-- Transpose, using fixed coordinates on input. -/
def pulling (A : E →L[ℝ] F) : (F →L[ℝ] ℝ) →L[ℝ] E :=
  ∑ i, ((ContinuousLinearMap.id ℝ ℝ).smulRight (finBasis ℝ E i)) ∘L
    apply ℝ ℝ (A (finBasis ℝ E i))

theorem pulling_onto {A : E →L[ℝ] F} (h : Function.Surjective A) :
    (A ∘L pulling A).IsInvertible := by
  let M := (A ∘L pulling A).toLinearMap
  suffices k : Function.Injective M by
    have d : Module.finrank ℝ (F →L[ℝ] ℝ) = Module.finrank ℝ F :=
      LinearMap.toContinuousLinearMap.symm.finrank_eq.trans Subspace.dual_finrank_eq
    have j := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp k
    exact ⟨(LinearEquiv.ofBijective M ⟨k, j⟩).toContinuousLinearEquiv, rfl⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  change A (pulling A v) = 0 at hv
  have hh : ∑ i, v (A (finBasis ℝ E i)) * v (A (finBasis ℝ E i)) = 0 := by
    simpa [pulling, sum_apply] using congrArg v hv
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)] at hh
  have e : (v ∘L A).toLinearMap = 0 :=
    (finBasis ℝ E).ext (fun i => mul_self_eq_zero.mp (hh i (Finset.mem_univ _)))
  ext y
  obtain ⟨x, rfl⟩ := h y
  exact DFunLike.congr_fun e x

def drive (A : E →L[ℝ] F) : F →L[ℝ] E :=
  pulling A ∘L (A ∘L pulling A).inverse

theorem drive_eq {A : E →L[ℝ] F} (h : Function.Surjective A) (x) : A (drive A x) = x :=
  (pulling_onto h).self_apply_inverse x

theorem drive_cont {A : E →L[ℝ] F} (h : Function.Surjective A) : ContinuousAt drive A := by
  have hp : ContinuousAt pulling A := by
    apply Continuous.continuousAt
    unfold pulling
    have aux (X : Type) [NormedAddCommGroup X] : ContinuousAdd X := inferInstance
    have : ContinuousAdd ((F →L[ℝ] ℝ) →L[ℝ] E) := aux ((F →L[ℝ] ℝ) →L[ℝ] E)
    exact continuous_finsetSum _ (fun _ _ => continuous_const.clm_comp
      ((apply ℝ ℝ).continuous.comp (continuous_id.clm_apply continuous_const)))
  have hi := (pulling_onto h).contDiffAt_map_inverse (n := 0)
  exact hp.clm_comp (hi.continuousAt.comp (f := fun B => B ∘L pulling B)
    (continuousAt_id.clm_comp hp))

end

private theorem couple {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {X : Type} [TopologicalSpace X] {a b : X → E →L[ℝ] F} {x}
    (h : ContinuousAt a x) (k : ContinuousAt b x) :
    ContinuousAt (fun y => (a y).prod (b y)) x :=
  (ContinuousLinearMap.prodL ℝ).continuous.continuousAt.comp (h.prodMk k)

open scoped unitInterval
open Flight

structure Ready (k : ℕ) (a : Road) (m : Mark) (δ : ℕ → ℝ) (A : Aim) : Prop
    extends Strung k a m δ where
  aim : A.OK m a

structure Edge (g : Fabric) (b : Bool) (u v : Sky) (t : ℝ) (P : V 4 →L[ℝ] V 2) : Prop where
  hit : Hit g b u v t
  contact : Contact g b u v t
  fst : Transect g b (sky g b b u t) P
  snd : Transect g b (sky g b b v t) P

def port (m : Mark) : Cards Sky := fun n s i => (m.node n s i).ray

namespace Ready
variable {k n : ℕ} {a : Road} {m : Mark} {δ : ℕ → ℝ} {A : Aim} {s : I} {i j : UnitID}
variable (H : Ready k a m δ A)
include H

theorem air (s) (hi : i.Active n) :
    Air (k + n) (a.pitch n) (a.raw n s) i.origin (port m n s i) :=
  (H.node n s hi).aboard.port.air (H.course n s).toBasic

theorem port_here (s) (hi : i.Active n) :
    here (a.raw n s) i.origin (m.node n s i) =
      fun t => (sky (a.raw n s) i.origin i.origin (port m n s i) t).1 :=
  funext ((H.node n s hi).aboard.here (H.course n s))

variable [BasinAPI] [ArenaAPI] [ChangeAPI] [LabelAPI]

theorem edge (s) (hi : i.Active n) :
    Edge (a.raw n s) i.origin (port m n s i) (port m n s i.succ) (m.time n s i) (A.P n s i) := by
  have hj : i.succ.Active n := hi
  have U := H.air s hi
  have W := H.air s hj
  rw [UnitID.succ_origin] at W
  have hm : Hit _ _ (port m n s i) (port m n s i.succ) _ :=
    ((H.node n s hi).aboard.same (H.course n s)).symm.meet
      ((H.node n s hj).aboard.same (H.course n s)).symm (H.hit n s hi)
  have c := U.contact W (H.earlier n s hi hj rfl i.toTag.lt_succ) hm
  have ku := (U.deriv_sky hm.left).leftPartD.deriv
  have kw := (W.deriv_sky hm.right).leftPartD.deriv
  have f := H.aim.frame n s hi
  have e := H.port_here s hj
  rw [UnitID.succ_origin] at e
  rw [Frame, H.port_here s hi, e, ku, kw] at f
  have x := U.point hm.left
  have y := W.point hm.right
  exact ⟨hm, c,
    transect (x.state hm.left).sliced x.ne y.ne hm.eq c.transverse f.1 f.2.1 f.2.2,
    transect (y.state hm.right).sliced y.ne x.ne hm.eq.symm c.transverse.symm f.1 f.2.2 f.2.1⟩

theorem back (s) (hi : i.Active n) :
    Edge (a.raw n s) i.origin (port m n s i.prev) (port m n s i)
      (m.time n s i.prev) (A.P n s i.prev) := by
  simpa using H.edge s (i := i.prev) hi

end Ready

/-- Sky variation at one vertex → impact at the next and previous contacts. -/
def pedal (a : Road) (m : Mark) (A : Aim) : Cards (Sky →L[ℝ] V 2 × V 2) :=
  fun n s i =>
    let D j := A.P n s j ∘L reachD (a.raw n s) i.origin (port m n s i) (m.time n s j)
    (D i).prod (D i.prev)

/-- Sign: want the projected gap (target minus source) equal to the request.
We'll only give velocities to A-rays. Each controls the impacts at both its edges. -/
def want (A : Aim) : Cards (V 2 × V 2) :=
  fun n s i => (-A.ip n s i, A.ip n s i.prev)

def toNode (x : Sky) : Node := (x.1, x.2, 0)

def accel (a : Road) (m : Mark) (A : Aim) : Cards Node :=
  fun n s i =>
    if i.half then 0 else toNode (drive (pedal a m A n s i) (want A n s i))

namespace Ready
variable {k n : ℕ} {a : Road} {m : Mark} {δ : ℕ → ℝ} {A : Aim} {s : I} {i j : UnitID}
variable (H : Ready k a m δ A)
include H
variable [BasinAPI] [ArenaAPI] [ChangeAPI] [LabelAPI] [RayAPI]

theorem pedal_onto (s) (hi : i.Active n) (hf : i.half = false) :
    Function.Surjective (pedal a m A n s i) := by
  have e := H.edge s hi
  have w := H.back s hi
  have U := H.air s hi
  have ok : OK (a.raw n s) i.origin
      (sky (a.raw n s) i.origin i.origin (port m n s i) (m.time n s i)) :=
    ⟨by simpa only [H.port_here s hi] using H.short_track n s hi hf,
      (U.point e.hit.left).ne⟩
  rintro ⟨x, y⟩
  obtain ⟨v, l, r⟩ := U.double e.hit.left w.hit.right
    (w.contact.between.2.trans e.contact.between.1).ne ok e.fst w.snd x y
  exact ⟨v, Prod.ext l r⟩

theorem pedal_eq (s) (hi : i.Active n) (hf : i.half = false) :
    pedal a m A n s i (accel a m A n s i).ray = want A n s i := by
  rw [accel, ite_eq_right (by simp [hf])]
  exact drive_eq (H.pedal_onto s hi hf) _

end Ready

def impulse (a : Road) (m : Mark) (v : Cards Node) (n : ℕ) (s : I) (i j : UnitID) : V 4 :=
  reachD (a.raw n s) j.origin (port m n s j) (m.time n s i) (v n s j).ray

def jump (a : Road) (m : Mark) (v : Cards Node) : Cards (V 4) :=
  fun n s i => impulse a m v n s i i.succ - impulse a m v n s i i

/-- A simultaneous first-order solution. -/
structure Driven (k : ℕ) (a : Road) (m : Mark) (δ : ℕ → ℝ) (A : Aim) (v : Cards Node) : Prop
    extends Ready k a m δ A where
  matching : Cards.Match v a.schedule (fun _ => id)
  single : Cards.Single v
  effect (n s) {i : UnitID} : i.Active n →
    A.P n s i (jump a m v n s i) = A.ip n s i

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.port {x : Node} {x' : Hy Node}
    (hx : Near (𝓝 x) x') : Near (𝓝 x.ray) x'.ray :=
  hx.fst.prodMk hx.snd.fst

namespace Ready
variable {k n : ℕ} {a : Road} {m : Mark} {δ : ℕ → ℝ} {A : Aim} {s : I} {i j : UnitID}
variable (H : Ready k a m δ A)
include H

theorem node_near (hi : i.Active n) {s' : Hy I} (hs : Near (𝓝 s) s') :
    Near (𝓝 (m.node n s i)) (m.node n s' i) :=
  (H.node_match.cont n hi).continuousAt.tendsto.comp hs

theorem time_near (hi : i.Active n) {s' : Hy I} (hs : Near (𝓝 s) s') :
    Near (𝓝 (m.time n s i)) (m.time n s' i) :=
  (H.time_match.cont n hi).continuousAt.tendsto.comp hs

theorem wake (hi : i.Active n) {s' : Hy I} (hs : Near (𝓝 s) s') :
    Wake (k + n) (k + n) (a.pitch n) (a.raw n s') (a.raw n s) i.origin
      (port m n s' i) (port m n s i) :=
  (H.calm n hs).wake (H.air s hi).toOK (H.node_near hi hs).port

theorem accel_join (hi : i.Active n) : accel a m A n 1 i = accel a m A (n + 1) 0 i := by
  have hj : i.prev.Active n := hi
  simp only [accel, pedal, port, want, H.join, H.node_match.join n hi,
    H.aim.P_match.join n hi, H.aim.P_match.join n hj,
    H.time_match.join n hi, H.time_match.join n hj,
    H.aim.ip_match.join n hi, H.aim.ip_match.join n hj]

theorem accel_single : Cards.Single (accel a m A) := by
  intro n s i j hi e
  have hi' : i.prev.Active n := hi
  have e' : i.prev.Twin j.prev := ⟨e.1, congrArg Tag.prev e.2⟩
  simp only [accel, pedal, port, want, e.1, e.2, H.node_single _ _ hi e,
    H.aim.P_single _ _ hi e, H.aim.P_single _ _ hi' e',
    H.time_single _ _ hi e, H.time_single _ _ hi' e',
    H.aim.ip_single _ _ hi e, H.aim.ip_single _ _ hi' e']

theorem port_echo (s) (hi : i.Active n) (l : ℤ) :
    port m n s (i.shift (l * a.pitch n)) = (port m n s i).shift (shift (l * a.pitch n)) := by
  rw [port, H.node_match.echo n s hi]; rfl

theorem accel_echo (s) (hi : i.Active n) (l : ℤ) :
    accel a m A n s (i.shift (l * a.pitch n)) = accel a m A n s i := by
  have hj : i.prev.Active n := hi
  simp only [accel, pedal, want, UnitID.shift_origin, UnitID.shift_toTag, Tag.shift_half,
    UnitID.prev_shift, H.port_echo s hi l]
  rw [H.aim.P_match.echo n s hi, H.aim.P_match.echo n s hj,
    H.time_match.echo n s hi, H.time_match.echo n s hj,
    H.aim.ip_match.echo n s hi, H.aim.ip_match.echo n s hj,
    (H.day n s l).reach, (H.day n s l).reach]
  rfl

variable [BasinAPI] [ArenaAPI] [ChangeAPI] [LabelAPI]

theorem pedal_cont (s) (hi : i.Active n) : ContinuousAt (fun r => pedal a m A n r i) s := by
  have c {j : UnitID} (hj : j.Active n)
      (ht : cross (a.raw n s) i.origin i.origin (port m n s i) radius ≤ m.time n s j) :
      ContinuousAt (fun r => A.P n r j ∘L
        reachD (a.raw n r) i.origin (port m n r i) (m.time n r j)) s :=
    (H.aim.P_match.cont n hj).continuousAt.clm_comp (tendsto_iff_near.mpr
      fun _ hr => (H.wake hi hr).reach ht (H.time_near hj hr))
  exact couple (c hi (H.edge s hi).hit.left)
    (c (j := i.prev) hi (H.back s hi).hit.right)

variable [RayAPI]

theorem accel_cont (hi : i.Active n) : Continuous (fun s => accel a m A n s i) := by
  unfold accel
  split_ifs with h
  · exact continuous_const
  have w : Continuous (fun s => want A n s i) :=
    (H.aim.ip_match.cont n hi).neg.prodMk (H.aim.ip_match.cont n (i := i.prev) hi)
  have c : Continuous toNode := by unfold toNode; fun_prop
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have d := (drive_cont (H.pedal_onto s hi (by simpa using h))).comp
    (f := fun s => pedal a m A n s i) (H.pedal_cont s hi)
  exact c.continuousAt.comp (d.clm_apply w.continuousAt)

omit H [RayAPI] [LabelAPI] [BasinAPI] [ArenaAPI] [ChangeAPI] in
theorem zero_impulse (h : j.half = true) :
    impulse a m (accel a m A) n s i j = 0 := by
  rw [impulse, accel, ite_eq_left h]
  exact map_zero _

theorem force (s) (hi : i.Active n) :
    A.P n s i (jump a m (accel a m A) n s i) = A.ip n s i := by
  unfold jump
  cases h : i.half
  · rw [zero_impulse (j := i.succ) (by simp [h]), zero_sub, map_neg]
    have e := congrArg Prod.fst (H.pedal_eq s hi h)
    exact neg_eq_iff_eq_neg.mpr e
  · rw [zero_impulse h, sub_zero]
    have e := congrArg Prod.snd (H.pedal_eq s (i := i.succ) hi (by simp [h]))
    change A.P n s i.succ.prev (impulse _ _ _ n s i.succ.prev i.succ) = A.ip n s i.succ.prev at e
    simpa only [UnitID.prev_succ] using e

theorem start : ∃ v, Driven k a m δ A v :=
  ⟨_, H, ⟨fun _ => H.accel_cont, fun _ => H.accel_join, fun _ s => H.accel_echo s⟩,
    H.accel_single, fun _ s => H.force s⟩

end Ready
end Layout
end PRS
end

/-!
# Detuning
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

/-! ## Separation by impact -/

private theorem two_scales {x : Hy ℝ} (hx : Ev (0 < x)) (y : Hy ℝ) :
    ∃ (K : Hy ℝ) (a b : ℝ), ((a, b) : ℝ × ℝ) ≠ 0 ∧ Near (𝓝 a) (K * x) ∧ Near (𝓝 b) (K * y) := by
  let K : Hy ℝ := ‖(x, y)‖⁻¹
  have h : Ev (K • (x, y) ∈ Metric.sphere 0 1) := by
    filter_upwards [hx] with i hi
    have hp : 0 < ‖(x, y)‖ := norm_pos_iff.mpr (fun e => hi.ne' (congrArg Prod.fst e))
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  obtain ⟨⟨a, b⟩, hab, near⟩ := (isCompact_sphere ..).exists_near h
  exact ⟨K, a, b, fun he => by simp [he] at hab, near.fst, near.snd⟩

namespace Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} {b : Bool}
  {u v : Sky} {u' v' : Hy Sky} {s : ℝ} {t : Hy ℝ}
  (U : Wake k n p f g b u' u) (W : Wake k n p f g b v' v)
include U W
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI]

/-- Disjointness test at an edge: first order gap misaligned means the hits disappear.

Compare the two small scales (gap scale and putative meeting-time offset).
After normalizing by their joint size, write the ray-position difference
at the meeting as gap plus two first order slides in time. The resulting
trivialization of a nontrivial linear combination contradicts transversality
and nonzero projected gap. -/
theorem graze (he : Earlier g b u.1 v.1) {P} (E : Layout.Edge g b u v s P)
    (ht : Near (𝓝 s) t) {ε : Hy ℝ} (heps : Ev (0 < ε)) {q} (hne : P q ≠ 0)
    (hq : Near (𝓝 q) (ε⁻¹ • ((sky f b b v' t).1 - (sky f b b u' t).1))) :
    Ev (DisjointRay f b b u' v') := by
  have he' := U.earlier he U.hv.fst W.hv.fst
  refine eventually_all.mpr fun d => ev_forall.mpr fun z => ev_not.mpr fun h => ?_
  obtain ⟨r, hr, hm⟩ := U.meet W (he'.mono fun h _ => h) h
  obtain rfl := U.fly.origin W.fly he hm
  have hz : Near (𝓝 s) z := E.contact.unique hm ▸ hr
  obtain ⟨K, a, c, hac, ha, hc⟩ := two_scales heps (z - t)
  have hspan : SpanD K t z s c := ⟨ht, hz, hc⟩
  have d1 := U.slide_time E.hit.left hspan
  have d2 := W.slide_time E.hit.right hspan
  have eq := (d1.sub d2).eq_of_eq (ha.smul hq) (by
    filter_upwards [heps, h] with i hi hm
    rw [← smul_sub, hm.eq, sub_sub_sub_cancel_left, mul_smul, smul_inv_smul₀ hi.ne'])
  rw [← smul_sub] at eq
  have az : a = 0 := by
    simpa [E.fst.kill, E.snd.kill, hne] using congrArg P eq.symm
  rw [az, zero_smul] at eq
  have cz := (smul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr E.contact.transverse)
  exact hac (Prod.ext az cz)

end Wake
end Flight

open scoped unitInterval
namespace Layout
open Flight

/-! ## Moving the nodes -/

private def offset (b : Bool) : Node := if b then (tx 1 0, 0) else 0

private theorem adjust (b : Bool) (x v : Node) (ε : ℝ) :
    Node.shift (if b then ε ^ 2 else 0) (x + ε • v) =
      x + ε • (v + ε • offset b) := by
  rw [smul_add, smul_smul, ← pow_two, ← add_assoc]
  generalize ε ^ 2 = t
  cases b <;> apply Prod.ext <;> simp [Node.shift, Node.event, offset, ← tx_smul]

theorem twin_active {i j : UnitID} {n} (h : i.Twin j) (hi : i.Active n) : j.Active n :=
  h.2 ▸ hi

namespace Driven
variable {k n : ℕ} {a : Road} {m : Mark} {δ : ℕ → ℝ} {A : Aim} {s : I} {i j : UnitID}
variable {v : Cards Node} (D : Driven k a m δ A v)
include D

theorem move_echo (n s ε) : Repeat n (a.pitch n) (move m v ε n s) := by
  intro i hi l
  rw [move, adjust, D.node_match.echo n s hi, D.matching.echo n s hi, move, adjust]
  apply Prod.ext <;> simp [Node.shift, Node.event, add_right_comm, Road.pitch]

theorem twins (s ε) (hi : i.Active n) (h : i.Twin j) (lt : i.sib < j.sib) :
    (move m v ε n s j).event = (move m v ε n s i).event + tx (ε ^ 2) 0 := by
  obtain ⟨f, t⟩ : i.sib = false ∧ j.sib = true := by
    revert lt; cases i.sib <;> cases j.sib <;> decide
  simp [move, Node.shift, Node.event, f, t, D.node_single n s hi h, D.single n s hi h]

theorem baseline (s) (hi : i.Active n) (h : i.Twin j) :
    rayOf m a n s i = rayOf m a n s j := by
  rw [rayOf, h.1, D.node_single n s hi h]; rfl

theorem edge_at [BasinAPI] [ArenaAPI] [ChangeAPI] [LabelAPI]
    (s) (hi : i.Active n) (h : i.succ.Twin j) :
    Edge (a.raw n s) i.origin (port m n s i) (port m n s j) (m.time n s i) (A.P n s i) := by
  simpa only [port, D.node_single n s (i := i.succ) hi h] using D.edge s hi

theorem impulse_at (s) (hi : i.Active n) (h : i.succ.Twin j) :
    jump a m v n s i = impulse a m v n s i j - impulse a m v n s i i := by
  have hj : i.succ.Active n := hi
  simp only [jump, impulse, port, h.1, D.node_single n s hj h, D.single n s hj h]

variable {s' : Hy I} (hs : Near (𝓝 s) s')
  {ε : Hy ℝ} (he : Near (𝓝[>] 0) ε)
include hs he

theorem span (hi : i.Active n) :
    SpanD ε⁻¹ (m.node n s' i) (move m v ε n s' i) (m.node n s i) (v n s i) := by
  have hv : Near (𝓝 (v n s i)) (v n s' i) :=
    (D.matching.cont n hi).continuousAt.tendsto.comp hs
  have ht := hv.add (he.of_within.smul (Near.const (offset i.sib)))
  rw [zero_smul, add_zero] at ht
  have hx := D.node_near hi hs
  simp only [move, adjust]
  refine ⟨hx, by simpa using hx.add (he.of_within.smul ht), ht.congr ?_⟩
  have hp : Ev (0 < ε) := he.mem_of_within
  filter_upwards [hp] with u hu
  rw [add_sub_cancel_left, inv_smul_smul₀ hu.ne']

theorem span_port (hi : i.Active n) :
    SpanD ε⁻¹ (port m n s' i) (move m v ε n s' i).ray (port m n s i) (v n s i).ray := by
  have h := D.span hs he hi
  exact ⟨h.left.port, h.right.port, h.scaled.port⟩

theorem port_wake (hi : i.Active n) :
    Wake (k + n) (k + n) (a.pitch n) (a.raw n s') (a.raw n s) i.origin
      (move m v ε n s' i).ray (port m n s i) :=
  (D.calm n hs).wake (D.air s hi).toOK (D.span_port hs he hi).right

/-! ## Impact -/

variable [BasinAPI] [ChangeAPI]

theorem sweep (hi : i.Active n) (hj : j.Active n)
    (ht : cross (a.raw n s) j.origin j.origin (port m n s j) radius ≤ m.time n s i) :
    Near (𝓝 (impulse a m v n s i j))
      (ε⁻¹ • ((sky (a.raw n s') j.origin j.origin (move m v ε n s' j).ray (m.time n s' i)).1 -
        (sky (a.raw n s') j.origin j.origin (port m n s' j) (m.time n s' i)).1)) := by
  have h := (D.span_port hs he hj).prod (SpanD.refl _ (D.time_near hi hs))
  exact (h.map ((D.wake hj hs).vizC ht)).scaled.fst

variable [ArenaAPI] [LabelAPI]

theorem gap (hi : i.Active n) (h : i.succ.Twin j) :
    Near (𝓝 (jump a m v n s i))
      (ε⁻¹ • ((sky (a.raw n s') i.origin i.origin (move m v ε n s' j).ray (m.time n s' i)).1 -
        (sky (a.raw n s') i.origin i.origin (move m v ε n s' i).ray (m.time n s' i)).1)) := by
  have e : i.origin = j.origin := h.1
  have hit := (D.edge_at s hi h).hit
  have l := D.sweep hs he hi hi hit.left
  have r := D.sweep hs he hi (twin_active h hi) (e ▸ hit.right)
  rw [← e] at r
  rw [D.impulse_at s hi h]
  refine (r.sub l).congr (Ev.of_forall fun [_] => ?_)
  rw [← smul_sub, (D.edge_at s' hi h).hit.eq, sub_sub_sub_cancel_right]

end Driven

def Free (g : Fabric) (F : UnitID → Node) (i j : UnitID) : Prop :=
  DisjointRay g i.origin j.origin (takeoff g F i) (takeoff g F j)

theorem Free.swap {g F i j} (h : Free g F i j) : Free g F j i := DisjointRay.symm h

namespace Driven
variable {k n : ℕ} {a : Road} {m : Mark} {δ : ℕ → ℝ} {A : Aim} {s : I} {i j : UnitID}
variable {v : Cards Node} (D : Driven k a m δ A v)
include D
variable {s' : Hy I} (hs : Near (𝓝 s) s')
  {ε : Hy ℝ} (he : Near (𝓝[>] 0) ε)
include hs he
variable [BasinAPI] [ChangeAPI] [RayAPI] [LabelAPI] [LensAPI]
  [TransferAPI] [GentleTransferAPI] [DynamicsAPI]

theorem safe (hi : i.Active n) :
    Ev (SafeNode (a.raw n s') i.origin (move m v ε n s' i)) :=
  (D.calm n hs).node (D.node n s hi) (D.span hs he hi).right

theorem fly (hi : i.Active n) :
    Wake (k + n) (k + n) (a.pitch n) (a.raw n s') (a.raw n s) i.origin
      (takeoff (a.raw n s') (move m v ε n s') i) (rayOf m a n s i) :=
  (D.calm n hs).wake (D.node n s hi).safe.toOK
    ((D.calm n hs).go (D.node n s hi) (D.span hs he hi).right)

variable [ArenaAPI]

theorem impact (hi : i.Active n) (h : i.succ.Twin j) :
    Near (𝓝 (jump a m v n s i))
      (ε⁻¹ • (here (a.raw n s') i.origin (move m v ε n s' j) (m.time n s' i)
        - here (a.raw n s') i.origin (move m v ε n s' i) (m.time n s' i))) := by
  refine (D.gap hs he hi h).congr ?_
  filter_upwards [D.safe hs he hi, D.safe hs he (twin_active h hi)] with t l r
  rw [← show i.origin = j.origin from h.1] at r
  rw [l.aboard.here (D.course n s'), r.aboard.here (D.course n s')]

/-! ## Pair tests -/

theorem intended (hi : i.Active n) (h : i.succ.Twin j) :
    Ev (Free (a.raw n s') (move m v ε n s') i j) := by
  have hj := twin_active h hi
  have e : i.origin = j.origin := h.1
  have lt : i.toTag < j.toTag := by rw [← h.2]; exact i.toTag.lt_succ
  have U := D.port_wake hs he hi
  have W := D.port_wake hs he hj
  rw [← e] at W
  have ne : A.P n s i (jump a m v n s i) ≠ 0 := by
    rw [D.effect n s hi]; exact D.aim.ne n s hi
  have g := U.graze W (D.earlier n s hi hj e lt) (D.edge_at s hi h) (D.time_near hi hs)
    he.mem_of_within ne (D.gap hs he hi h)
  filter_upwards [g, D.safe hs he hi, D.safe hs he hj] with t d l r b z meet
  have k := (l.aboard.same (D.course n s')).symm.meet (r.aboard.same (D.course n s')).symm meet
  rw [← e] at k
  exact d b z k

theorem unrelated (hi : i.Active n) (hj : j.Active n) (h : Apart i j) :
    Ev (Free (a.raw n s') (move m v ε n s') i j) :=
  (D.fly hs he hi).disjoint (D.fly hs he hj)
    (fun e => by simpa [rayOf] using D.earlier n s hi hj e (h e).1) (D.apart n s hi hj h)

theorem sibling (hi : i.Active n) (h : i.Twin j) (lt : i.sib < j.sib) :
    Ev (Free (a.raw n s') (move m v ε n s') i j) := by
  have U := D.fly hs he hi
  have W := D.fly hs he (twin_active h hi)
  rw [← D.baseline s hi h] at W
  unfold Free
  rw [← h.1]
  refine (U.short U.ok U.hv W.hv U.ok.track.vertical (Near.const _) ?_).mono And.right
  have hp : Ev (0 < ε) := he.mem_of_within
  filter_upwards [hp] with t p
  refine ⟨ε ^ 2, pow_pos p _, ?_⟩
  simp [takeoff, D.twins s' ε hi h lt, ← tx_smul]

theorem sorted (hi : i.Active n) (hj : j.Active n) (h : i < j) :
    Ev (Free (a.raw n s') (move m v ε n s') i j) := by
  rcases UnitID.lt_iff.mp h with l | ⟨e, t | ⟨t, b⟩⟩
  · exact D.unrelated hs he hi hj (fun e => (l.ne e).elim)
  · by_cases w : i.toTag.succ = j.toTag
    · exact D.intended hs he hi ⟨e, w⟩
    · exact D.unrelated hs he hi hj (fun _ => ⟨t, w⟩)
  · exact D.sibling hs he hi ⟨e, t⟩ b

theorem pair (hi : i.Active n) (hj : j.Active n) :
    Ev (i ≠ j → Free (a.raw n s') (move m v ε n s') i j) := by
  refine ev_imp.mpr fun h => ?_
  rcases lt_or_gt_of_ne (eventually_const.mp h) with l | l
  · exact D.sorted hs he hi hj l
  · exact (D.sorted hs he hj hi l).mono Free.swap

end Driven

/-! ## Uniformity -/

def GoodSlots (n : ℕ) (g : Fabric) (F : UnitID → Node) : Prop :=
  ∀ i : UnitID, i.Active n → SafeNode g i.origin (F i) ∧ InSlot i (F i)

def GoodPairs (n : ℕ) (g : Fabric) (F : UnitID → Node) : Prop :=
  ∀ i j : UnitID, i.Active n → j.Active n → i.slot ≤ j.slot → i ≠ j → Free g F i j

namespace Driven
variable {k n : ℕ} {a : Road} {m : Mark} {δ : ℕ → ℝ} {A : Aim} {s : I} {i j : UnitID}
variable {v : Cards Node} (D : Driven k a m δ A v)
include D

theorem clean {ε} (he : 0 < ε)
    (slots : GoodSlots n (a.raw n s) (move m v ε n s))
    (order : InOrder n (a.raw n s) (move m v ε n s))
    (pairs : GoodPairs n (a.raw n s) (move m v ε n s)) :
    Clear n (a.raw n s) (move m v ε n s) where
  node hi := (slots _ hi).1
  slot hi := (slots _ hi).2
  earlier {i j} hi hj e lt := by
    rcases UnitID.lt_iff.mp lt with l | ⟨_, l | ⟨t, b⟩⟩
    · exact (l.ne e).elim
    · exact order i j hi hj e l
    rw [D.twins s ε hi ⟨e, t⟩ b]
    exact ((slots i hi).1.track.height (by simp) (by simp [pow_pos he])).earlier
  disjoint {i j} hi hj ne := by
    rcases le_total i.slot j.slot with h | h
    · exact pairs i j hi hj h ne
    · exact (pairs j i hj hi h ne.symm).swap

variable {s' : Hy I} (hs : Near (𝓝 s) s')
  {ε : Hy ℝ} (he : Near (𝓝[>] 0) ε)
include hs he
variable [BasinAPI] [ChangeAPI] [RayAPI] [LabelAPI] [LensAPI]
  [TransferAPI] [GentleTransferAPI]

theorem order (n : ℕ) : Ev (InOrder n (a.raw n s') (move m v ε n s')) := by
  refine in_order (a.schedule.pos n) (Ev.of_forall (D.course _ _))
    (Ev.of_forall (fun hi => D.move_echo _ _ _ hi)) ?_
  intro i j hi hj
  refine ev_imp.mpr fun e => ev_imp.mpr fun l => ?_
  exact (D.calm n hs).earlier (D.earlier n s hi hj (eventually_const.mp e)
    (eventually_const.mp l)) (D.span hs he hi).right.fst (D.span hs he hj).right.fst

variable [DynamicsAPI]

theorem slots (n : ℕ) : Ev (GoodSlots n (a.raw n s') (move m v ε n s')) := by
  refine echo_one (a.schedule.pos n) ?_ ?_
  · refine Ev.of_forall ?_
    intro u i hi h l
    rw [D.move_echo _ _ _ hi]
    exact ⟨(D.day _ _ _).node h.1, h.2.echo _⟩
  · exact fun _ hi => (D.safe hs he hi).and ((D.slot n s hi).near (D.span hs he hi).right)

variable [ArenaAPI]

theorem far (hi : i.Active n) (hj : j.Active n) {l : Hy ℤ} (hl : Near atTop l) :
    Ev (Free (a.raw n s') (move m v ε n s') i (j.shift (l * a.pitch n))) := by
  simp only [Free, UnitID.shift_origin,
    fun [UIdx] => (D.move_echo n s' ε).takeoff (D.course n s') hj l]
  refine (D.fly hs he hi).far (D.fly hs he hj) (D.node n s hi).safe (D.node n s hj).safe hl ?_
  obtain ⟨q, lt⟩ := tag_offset i j (a.schedule.pos n)
  filter_upwards [D.order hs he n, hl.ev (eventually_ge_atTop q)] with t o le e
  have h := o i (j.shift (q * a.pitch n)) hi hj e lt
  rw [D.move_echo n s' ε hj] at h
  simp only [takeoff, launch_event]
  exact Earlier.later h (echo_mono _ le)

theorem pairs (n : ℕ) : Ev (GoodPairs n (a.raw n s') (move m v ε n s')) := by
  refine echo_two (a.schedule.pos n) ?_ ?_
  · filter_upwards [D.slots hs he n] with t slots i j hi hj h l ne
    have f := h (by rintro rfl; exact ne rfl)
    rw [Free, (D.move_echo n s' ε).takeoff (D.course n s') hi,
        (D.move_echo n s' ε).takeoff (D.course n s') hj]
    exact (D.day n s' l).disjoint (slots i hi).1.safe.toOK (slots j hj).1.safe.toOK f
  · intro i j hi hj
    refine ev_forall.mpr fun l => ev_imp.mpr fun hl => ?_
    rcases int_choice hl with ⟨q, _, eq⟩ | hu
    · filter_upwards [D.pair hs he hi (j := j.shift (q * a.pitch n)) hj, eq] with t f e
      rwa [e]
    · exact (D.far hs he hi hj hu).mono (fun h _ => h)

omit hs he in
theorem shot : Shot m A a v where
  matching := D.matching
  single := D.single
  clear n := by
    refine eventually_iff_near.mpr fun ε he => ev_forall.mpr fun s' => ?_
    obtain ⟨s, _, hs⟩ := isCompact_univ.exists_near (x := s') (Ev.of_forall (mem_univ _))
    filter_upwards [he.mem_of_within, D.slots hs he n, D.order hs he n, D.pairs hs he n] with _
      using D.clean
  impact n s i j hi h := by
    refine ⟨_, D.effect n s hi, tendsto_iff_near.mpr fun z hz => ?_⟩
    exact D.impact (tendsto_fst.comp hz) (tendsto_snd.comp hz) hi h

end Driven

/-! ## Conclusion -/

theorem makeLayout [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
    [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI] : Layout.API where
  prepare {k a} hk ha := by
    obtain ⟨S, dvd, f, E⟩ := Tour.perform (k := k) (a := a) ⟨ha, hk⟩
    refine ⟨S, dvd, fun δ hd => ?_⟩
    obtain ⟨m, L⟩ := E.read.mark δ hd
    refine ⟨m, L.toOK, fun A h => ?_⟩
    have R : Ready _ _ _ _ _ := ⟨L, h⟩
    obtain ⟨v, D⟩ := R.start
    exact ⟨v, D.shot⟩

end Layout
end PRS
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Layout.makeLayout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
