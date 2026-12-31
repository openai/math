module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop.RigNPolygonLoop
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

open scoped Names

open_stabilization_methods

/-!
# Gate legs and their endpoints

We examine the prelude in preparation for attaching the short steps.

* The terminal knot placement has heading determined by the leg,
  with a half-tooth bias. The heading is well poised by roundness and
  the tolerance in the prelude.
* At a single logic gate the terminal clusters have clearance even
  from one another's narrow null cones. This is the non-coincidence
  of a chord joining points on different generators of a flat double
  cone with any null vector.
* At a write the corresponding separation follows by the spatial
  separation provision.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.RealArith
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Index of a gate leg -/
@[ext]
structure Plug where
  a : Arm
  d : ℤ
  deriving DecidableEq

variable [Stock]

namespace Plug

variable (p : Plug)

def shift (k : ℤ) : Plug := ⟨p.a, p.d + k⟩
def gate := p.a.gate
def side := p.a.gateSide

def sign := p.side.sign

variable [UIdx]

def Valid := p.a ∈ s.c.arms
def leg := s.armLeg p.a p.d
def gatePost := s.gate p.a p.d
def tip := s.terminal p.a p.d

def repeatTime : ℝ := p.d * s.P

def enter := s.gateTime writeTime p.gate + p.repeatTime
def leave := s.termTime p.a + p.repeatTime
def early := if p.gate.Emits then p.sign * s.e else 0

/-- State at gate -/
def seat (x : Param) := (pre x).seat p.a

/-- State at terminal -/
def back (x : Param) := (pre x).back s writeTime (M (pin x)) p.a

/-- Event at gate -/
def start (x : Param) := tx p.enter (p.seat x).1

/-- Event at terminal -/
def stop (x : Param) := tx p.leave (p.back x).1

omit [Stock] [UIdx] in
lemma sign_cases : p.sign = -1 ∨ p.sign = 1 := by
  unfold sign; cases p.side <;> [left; right] <;> rfl

lemma leg_shift (k) : (p.shift k).leg = s.shift k p.leg :=
  s.toScore.armLeg_add ..

lemma gatePost_shift (k) : (p.shift k).gatePost = s.shift k p.gatePost :=
  s.toScore.gate_add ..

lemma tip_shift (k) : (p.shift k).tip = s.shift k p.tip :=
  s.toScore.terminal_add ..

lemma start_shift (k x) : (p.shift k).start x = post (k * s.P) (p.start x) := by
  simp [start, enter, repeatTime, post_tx, shift, add_mul, add_assoc, seat, gate]

lemma stop_shift (k x) : (p.shift k).stop x = post (k * s.P) (p.stop x) := by
  simp [stop, leave, repeatTime, post_tx, shift, add_mul, add_assoc, back]

lemma leave_eq (h : SetUp) : p.leave = s.tap p.tip.i + p.early := by
  change (s.cue _ : ℝ) * s.H + p.early + p.repeatTime = s.tap (s.center (.gate p.gate) p.d) + p.early
  rw [Score.center, h.tap_bar, ScorePlan.beat, Int.cast_add, Int.cast_mul, add_mul]
  nth_rw 3 [Tune.H]
  rw [mul_assoc, mul_div_cancel₀ _ h.K_pos.ne', add_right_comm]
  rfl

variable {p}

lemma Valid.gate_mem (h : p.Valid) : p.gate ∈ s.c.gates :=
  (s.c.mem_arms.mp h).1

lemma Valid.sign_fog (h : p.Valid) (hne : ¬ p.gate.Emits) : p.side = .past := by
  rcases p with ⟨a|g, _⟩
  · rfl
  exact (hne (s.c.mem_emitters.mp (s.c.away_mem_arms.mp h)).2).elim

lemma logic_time (he : p.gate.Emits) : p.leave - p.enter = p.sign * s.e := by
  unfold leave enter Tune.gateTime Tune.termTime
  unfold gate at *
  rw [ite_eq_left he, ite_eq_left he]
  unfold sign side
  ring

lemma write_time (he : ¬ p.gate.Emits) : p.leave - p.enter = -writeTime := by
  unfold leave enter Tune.gateTime Tune.termTime
  unfold gate at *
  rw [ite_eq_right he, ite_eq_right he]
  ring

lemma Valid.flow {x} (h : p.Valid)
    (hv : (pre x).Valid s writeTime (M (pin x)))
    (he : Bichar.shift p.repeatTime (M (pin x)) = M (pin x)) :
    Through (M (pin x)) pit p.enter (p.seat x) p.leave ∧
      ray (M (pin x)) p.enter (p.seat x) p.leave = p.back x := by
  unfold enter leave
  rw [← ray_shift, ← through_shift _ (U := pit) (fun z => by simp [pit, sp_add]), he]
  exact ⟨hv.through h, rfl⟩

end Plug

def Fits (p : Hy Plug) := Ev p.Valid

omit [Stock] in
lemma pit_sub : pit ⊆ Player.arena :=
  fun _ hz => lt_of_le_of_lt hz (by norm_num : (0.113 : ℝ)<0.116)

omit [Stock] in
lemma arena_open : IsOpen Player.arena :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

namespace Fits

variable {p : Hy Plug} (h : Fits p)
include h

lemma valid : Ev p.Valid := h
lemma arms : Ev (p.a ∈ s.c.arms) := h

lemma gate_mem : Ev (p.gate ∈ s.c.gates) := h.valid.mono (·.gate_mem)

variable [SiteCore] [Deal]

lemma cont_seat : Ev (ContinuousOn p.seat cube) := by
  filter_upwards [offers.family, h.valid] with _ g v
  exact (g.x v.gate_mem).prodMk (g.U v)

variable {x : Hy Param} (hx : SetDial x)
include hx

lemma cont_back [ChangeAPI] : Ev (ContinuousWithinAt p.back cube x) := by
  filter_upwards [hx.key, hx.mem, hx.style.valid, h.cont_seat, h.valid] with _ k mem st c hp
  let l := 𝓝[cube] x
  let g := M (pin x)
  let gi := M ∘ pin
  have tend : Tendsto pin l (𝓝 (pin x)) := pin_cont.continuousAt.continuousWithinAt
  have reg : ∀ z ∈ Player.arena, ∀ᶠ y : Param × V 4 in l ×ˢ 𝓝 z, Regular (gi y.1) y.2 := by
    intro z hz
    have ok : ∀ᶠ y in l, GoodKey (pin y) := tend.eventually (eventually_eventually_nhds.mpr k)
    filter_upwards [tendsto_fst.eventually ok, tendsto_snd.eventually (arena_open.mem_nhds hz)]
      with y a b using safe a.live b
  have met : TendsCOn 1 l gi g Player.arena :=
    fun z _ => ((k.m_tends2 z).of_le (by decide)).reindex tend
  have lt : Lite l gi g Player.arena :=
    lite_of_tends ⟨arena_open, fun _ => safe k.live, reg, fun z hz => (met z hz).of_le zero_le_one⟩ met
  exact lt.tendsto_ray ((st.through hp).mono pit_sub) tendsto_const_nhds (c _ mem) tendsto_const_nhds

lemma flow : Ev (Through (M (pin x)) pit p.enter (p.seat x) p.leave ∧
    ray (M (pin x)) p.enter (p.seat x) p.leave = p.back x) := by
  filter_upwards [hx.key, hx.style.valid, h.valid, ready] with _ k v b r using b.flow v (k.echo r p.d)

lemma logic (he : Ev p.gate.Emits) : Ev ((p.seat x).1 = 0) := by
  filter_upwards [hx.style.valid, h.gate_mem, he] with _ v b e using v.logic b e

lemma write (he : Ev (¬p.gate.Emits)) : ‖(p.seat x).1‖ ≐ 1 := offers.write hx h he

lemma pos : ‖(p.back x).1‖ ≲ s.e := hx.style.pos h

lemma stop : Central (p.stop x) := by
  simp only [Plug.stop, Central, sp_tx, near0]
  drum [h.pos hx]

lemma swing : p.back x ≋[s.b^2000] p.back 0 := by
  unfold Close; simp only [← dist_eq_norm]; exact offers.swing hx h

lemma swing_stop : p.stop x ≋[s.b^2000] p.stop 0 :=
  Close.txV .rfl (h.swing hx).fst

lemma seat_mass : ‖(p.seat x).2‖ ≐ 1 := by
  simpa only [ray_self] using! offers.trail hx h (.of_forall left_mem_uIcc)

lemma back_mass : ‖(p.back x).2‖ ≐ 1 := offers.trail hx h (.of_forall right_mem_uIcc)

lemma track {u : Hy ℝ} (hu : Ev (u ∈ uIcc p.enter p.leave)) :
    ‖(ray (M (pin x)) p.enter (p.seat x) u).2‖ ≐ 1 := by
  have ht : Ev (u - p.repeatTime ∈ uIcc (s.gateTime writeTime p.a.gate) (s.termTime p.a)) := by
    filter_upwards [hu] with _ g
    simpa only [mem_uIcc, sub_le_iff_le_add, le_sub_iff_add_le] using! g
  have tr : ‖(ray (M (pin x)) (s.gateTime writeTime p.gate) (p.seat x) (u - p.repeatTime)).2‖ ≐ 1 :=
    offers.trail hx h ht
  suffices Ev ((ray (M (pin x)) (s.gateTime writeTime p.gate) (p.seat x) (u - p.repeatTime)).2 =
    (ray (M (pin x)) p.enter (p.seat x) u).2) by vdrum [tr, this]
  filter_upwards [hx.key, ready] with _ k r
  have g := ray_shift p.repeatTime (M (pin x)) (s.gateTime writeTime p.gate) (p.seat x) (u - p.repeatTime)
  rw [show Bichar.shift p.repeatTime _ = _ from k.echo r p.d, sub_add_cancel] at g
  rw [g]; rfl

lemma freq {z : Hy (V 4)} (hz : ‖z - p.stop x‖ ≺ 1) :
    Ev (pitch (pin x) z (p.back x).2 ∈ Icc band⁻¹ band) := by
  obtain ⟨t, hs⟩ := (h.stop hx).here
  obtain ⟨q, hq, g⟩ := near_app (h.back_mass hx)
  have pitch := (hs.echo hz).pitch hx.small hq g
  have m := hs.m_look hx.small
  have tP := plumb t
  have low := (((m.prodMk hq).prodMk (m.map_nhds tP.ce))).map_nhds
    (pitch_map tP.sliced g _).continuousAt
  have sub : Icc (2 / band) (band / 2) ⊆ Ioo band⁻¹ band := by
    have b := band_min
    have bp : 0 < band := by linarith
    exact fun _ hv => ⟨lt_of_lt_of_le (by rw [←one_div]; exact div_lt_div_of_pos_right (by norm_num) bp) hv.1,
      hv.2.trans_lt (by linarith)⟩
  apply pitch.mem
  suffices h : _ ∈ Ioo band⁻¹ band from Icc_mem_nhds h.1 h.2
  apply sub
  apply isClosed_Icc.mem_of_tendsto low
  filter_upwards [hx.style.freq h.arms, hx.key, ready] with _ f k r
  unfold Prelude.freq at f
  simp only [up_erect] at f
  have e : M (pin x) (p.stop x) = M (pin x) ((pre x).backEvent s writeTime (M (pin x)) p.a) := by
    rw [Plug.stop, Plug.leave, ← post_tx]
    exact congrFun (k.echo r p.d) ((pre x).backEvent s writeTime (M (pin x)) p.a)
  rw [e]; exact f

end Fits

omit [Stock] in
lemma signNear (p : Hy Plug) : ∃ e, p.sign ↝ₛ e ∧ e ≠ 0 := by
  rcases ev_or.mp (.of_forall p.sign_cases) with h|h
  · exact ⟨_, (Near.const _).congr (h.mono Eq.symm), by norm_num⟩
  exact ⟨_, (Near.const _).congr (h.mono Eq.symm), by norm_num⟩

variable [SiteCore] [Deal]

lemma early_time (p : Hy Plug) : p.early ≲ s.e := by
  obtain ⟨e, g, _⟩ := signNear p
  rcases ev_or.mp (show Ev (p.early = p.sign * s.e ∨ p.early = 0) from
    .of_forall (by unfold Plug.early; intro; split <;> simp)) with h|h
  · drum [h, g.shR]
  · drum [h]

lemma Fits.duration {p : Hy Plug} (h : Fits p) :
    Ev (0 < p.sign * (p.leave - p.enter)) ∧
    s.e ≲ p.leave - p.enter ∧ p.leave - p.enter ≲ 1 := by
  obtain ⟨e, g, n⟩ := signNear p
  by_cases l : Ev p.gate.Emits
  · have t := l.mono Plug.logic_time
    exact ⟨by drum [t, g.shA n], by drum [t, g.shA n], by drum [t, g.shR]⟩
  have w := ev_not.mpr l
  have t := w.mono Plug.write_time
  have sign : Ev (p.sign = -1) := by
    filter_upwards [w, h.valid] with _ a b
    rw [Plug.sign, b.sign_fog a]; rfl
  have r := (Near.const writeTime).shA write_pos.ne'
  have v := (Near.const writeTime).ev_pos write_pos
  exact ⟨by drum [sign, t, v], by drum [t, r], by drum [t, r]⟩

/-! ## Gate heading -/

def spear (G : Mat 4 4) (p : V 3) :=
  (Bichar.vel G p 0)⁻¹ • Bichar.vel G p

def Plug.cast [UIdx] (p : Plug) (x : Param) (z : V 4) :=
  spear (M (pin x) z) (p.back x).2

def Plug.raw [UIdx] (p : Plug) := p.cast 0 (p.stop 0)

section
omit [Stock] [SiteCore] [Deal]

lemma dir_cont {v : V 3} (h : v ≠ 0) : ContinuousAt dir v :=
  (continuous_rad.continuousAt.inv₀ (rad_pos_iff.mpr h).ne').smul continuousAt_id

lemma spear_d {G : Mat 4 4} {p} (h : Plumb G) (hp : p ≠ 0)
    (hv : 0 < Bichar.vel G p 0) :
    ContDiffAt ℝ 1 (fun d => spear d.1 d.2) (G, p) := by
  have c := cd_vel (n := 1) h.sliced hp
  exact ((contDiffAt_pi.mp c 0).inv hv.ne').smul c

private lemma cap {v : V 3} (hv : v ≠ 0) (h : 0.96 ≤ dir v 0) :
    0 < v 0 ∧ Poised ((v 0)⁻¹ • v) := by
  have a := rad_pos_iff.mpr hv
  rw [dir, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ a] at h
  have p : 0 < v 0 := lt_of_lt_of_le (by positivity) h
  refine ⟨p, ?_, ?_, ?_⟩
  · exact inv_mul_cancel₀ p.ne'
  all_goals
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos p, inv_mul_le_iff₀ p, ←sq_le_sq₀
      (abs_nonneg _) (by positivity), sq_abs]
    have g := rad_sq v
    rw [dotProduct, Fin.sum_univ_three] at g
    norm_num at h ⊢
    rarith [g, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), pow_le_pow_left₀ (by positivity) h 2]
end

lemma poised_round (t) {q : V 3} (hq : q ≠ 0) (g : dir q 0 ≤ -0.966) :
    0 < Bichar.vel (hub t) q 0 ∧ Poised (spear (hub t) q) := by
  apply cap ((plumb t).vel_ne hq)
  have r := (round t).vel hq
  have a := (norm_le_pi_norm _ 0).trans_lt ((norm_le_rad _).trans_lt r)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_lt] at a
  norm_num at a g ⊢
  rarith [a.1, g]

namespace Fits

variable {p : Hy Plug} (h : Fits p)
  {x : Hy Param} (hx : SetDial x)
include h hx

lemma cone {t q} (hq : (p.back x).2 ↝ₛ q) :
    0 < Bichar.vel (hub t) q 0 ∧ Poised (spear (hub t) q) := by
  have n := hq.shNZ (h.back_mass hx)
  exact poised_round _ n (((hq.map_nhds (dir_cont n)).apply 0).le (.const _) ((hx.style.angle h).mono le_of_lt))

lemma casting {z : Hy (V 4)} (hz : Central z) :
    (∃ w, p.cast x z ↝ₛ w ∧ Poised w) ∧
      Ev (Throws (M (pin x) z) (p.back x).2 (p.cast x z)) ∧
      Ev (ContinuousAt (fun d => spear d.1 d.2) (M (pin x) z, (p.back x).2)) := by
  obtain ⟨q, hq, n⟩ := near_app (h.back_mass hx)
  obtain ⟨t, a⟩ := hz.here
  have m := a.m_look hx.small
  have r := plumb t
  obtain ⟨v, ps⟩ := h.cone hx (t := t) hq
  have vel := (m.prodMk hq).map_nhds (cd_vel (n := 1) r.sliced n).continuousAt
  refine ⟨⟨_, (m.prodMk hq).map_nhds (spear_d r n v).continuousAt, ps⟩, ?_, ?_⟩
  · filter_upwards [hq.mem (compl_singleton_mem_nhds n), (vel.apply 0).ev_pos v]
      with _ nn pv using ⟨nn, _, inv_pos.mpr pv, rfl⟩
  · filter_upwards [hq.mem (compl_singleton_mem_nhds n), (vel.apply 0).ev_pos v, hz.plumb_at hx.small]
      with _ nn pv a using (spear_d a nn pv).continuousAt

omit hx in
lemma raw : ∃ w, p.raw ↝ₛ w ∧ Poised w := (h.casting dial_zero (h.stop dial_zero)).1

lemma cast_sec {z : Hy (V 4)} (hz : z ≋[s.b^2] p.stop 0) :
    Sec s.b (p.cast x z) p.raw 0 := by
  obtain ⟨q, hq, n⟩ := near_app (h.back_mass dial_zero)
  obtain ⟨t, a⟩ := (h.stop dial_zero).here
  have m := (a.m_look dial_zero.small).prodMk hq
  have d : pin 0 ≋[s.b^2] pin x := Close.real.mpr (by drum [dial_zero.dial, hx.dial])
  have g := (a.center.m_close dial_zero.small (by drum []) hz.symm d).pair
    ((h.swing hx).snd.symm.mono (by drum []))
  exact Sec.small (g.cd m (g.near m (by drum [])) (spear_d (plumb t) n
    (h.cone dial_zero hq).1)) (by drum [])

end Fits

lemma cast_shift [UIdx] (r : SetUp) {x} (k : GoodKey (pin x)) (p : Plug) (d z) :
    (p.shift d).cast x (post (d * s.P) z) = p.cast x z := by
  have e : M (pin x) (post (d * s.P) z) = M (pin x) z := congrFun (k.echo r d) z
  rw [Plug.cast, e]; rfl

lemma nudge_post [UIdx] (r : SetUp) (k : ℤ) (z w c) :
    nudge (post (k * s.P) z) w c = nudge z w c := by
  rw [nudge, saw_post _ _ _ (zeroKey.echo r k)]; rfl

def Plug.dye [UIdx] (p : Plug) : Dye :=
  ⟨0, p.early, (p.back 0).1, nudge (p.stop 0) p.raw (p.sign / 2)⟩

omit [SiteCore] [Deal] in
lemma Plug.dye_mark [UIdx] (p : Plug) (r : SetUp) : p.dye.mark p.tip.i = p.stop 0 := by
  rw [stop, p.leave_eq r]; rfl

lemma Plug.dye_shift [UIdx] (p : Plug) (r : SetUp) (d) : (p.shift d).dye = p.dye := by
  have k : GoodKey (pin 0) := pin_zero.symm ▸ zeroKey
  rw [dye, raw, p.stop_shift, cast_shift r k, nudge_post r]
  rfl

namespace Fits

variable {p : Hy Plug} (h : Fits p)
include h

lemma plume : Feather (p.stop 0) p.dye.x p.raw (p.sign / 2) := by
  obtain ⟨t, g⟩ := (h.stop dial_zero).here
  obtain ⟨_, w, v⟩ := h.raw
  obtain ⟨_, e, _⟩ := signNear p
  exact .nudged g w (.inl (by rw [v.first]; simp)) (e.div (.const 2) (by norm_num))

lemma lasting : Lasting p.dye 0 := by
  obtain ⟨_, w, v⟩ := h.raw
  refine ⟨.const 0, by norm_num, ?_, early_time p, _, h.plume.near w, v⟩
  have r : prism 0 = 0 := by ext i; fin_cases i <;> simp [prism]
  rw [r, near0]
  change ‖s.ρ⁻¹ • (p.back 0).1‖ ≺ 1
  vdrum [h.pos dial_zero]

end Fits

/-! ## Clearance among terminal clusters -/

section
omit [Stock] [SiteCore] [Deal]

lemma not_double {G : Mat 4 4} {p q : V 3} (g : Sliced G)
    (hp : p ≠ 0) (hq : q ≠ 0) (d : dir p ≠ dir q) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    let z := a • tang G p - b • tang G q
    bil G z z ≠ 0 := by
  have h : tang G p ≠ tang G q := by
    rw [← dir_mom_tang g hp, ← dir_mom_tang g hq] at d
    exact fun e => d (by rw [e])
  have s := (sliced_iff_pos.mp g).2 _ (by simp) (sub_ne_zero.mpr h)
  convert mul_ne_zero (mul_ne_zero ha hb) s.ne' using 1
  simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, tang_null g hp, tang_null g hq]
  ring

lemma lag_wind {x y : V 4} {v : V 3} (h : sp (y - x) = lag x y • v) :
    y - x = lag x y • tx 1 v := by
  rw [←tx_smul, mul_one, ←h]
  exact (tx_sp (y - x)).symm

end

lemma Fleeting.null {θ d : Hy ℝ} {x y : Hy (V 4)} {v : V 4} {t}
    (h : Fleeting θ x y) (hx : Here x t) (hv : Sec d y x v) :
    bil (hub t) v v = 0 := by
  obtain ⟨p, k, e⟩ := h.wind_exists
  obtain ⟨q, hq, n⟩ := near_app k.4
  have w := hx.wind h.tune h.short hq n
  have a : d⁻¹ * lag x y ↝ₛ v 0 := hv.near.apply 0
  have g : v = v 0 • tang (hub t) q := by
    apply hv.near.unique
    apply (a.smul ((Near.const 1).shTx w)).congr
    filter_upwards [e] with _ r
    rw [mul_smul, ← lag_wind r]
  rw [g, bil_smul_smul, tang_null (plumb t).sliced n, mul_zero]

namespace Fits

variable {p : Hy Plug} (h : Fits p)
include h

lemma logic_gen {t} (he : Ev p.gate.Emits) (here : Here (p.start 0) t) :
    ∃ (q : V 3) (a : ℝ), q ≠ 0 ∧ a ≠ 0 ∧ (p.seat 0).2 ↝ₛ q ∧
      Sec s.e (p.stop 0) (p.start 0) (a • tang (hub t) q) := by
  let x : Hy (V 4) := p.start 0
  let y : Hy (V 4) := p.stop 0
  obtain ⟨q, g, n⟩ := near_app (h.seat_mass dial_zero)
  obtain ⟨a, ha, u⟩ := signNear p
  have tm : Ev (lag x y = p.sign * s.e) := he.mono Plug.logic_time
  have tiny : lag x y ↝ₛ 0 := near_zero_iff.mpr (by drum [tm, ha.shR])
  have w := here.wind dial_zero.small tiny g n
  refine ⟨q, a, n, u, g, .via (by drum []) (ha.smul ((Near.const 1).shTx w)) ?_⟩
  filter_upwards [tm, h.flow dial_zero] with _ eq j
  rw [smul_smul, mul_comm, ← eq]
  apply lag_wind
  have exit : fly (M (pin 0)) x (lag x y) (p.seat 0).2 = p.back 0 := by
    simpa only [fly, lag, add_sub_cancel, x, Plug.start, sp_tx] using! j.2
  have live : air (M (pin 0)) x (lag x y) (p.seat 0).2 := by
    simpa only [air, lag, add_sub_cancel, x, Plug.start, sp_tx] using! j.1.lives
  rw [blown live, exit, sp_sub]
  simp only [Plug.stop, sp_tx]
  rfl

lemma exclude_other {q : Hy Plug} (j : Fits q) {θ : Hy ℝ} {x y : Hy (V 4)}
    (hx : x ≋[unit] p.stop 0) (hy : y ≋[unit] q.stop 0)
    (hg : Ev (p.gate = q.gate)) (hd : Ev (p.d = q.d))
    (w : Fleeting θ x y) : Ev (p = q) := by
  by_cases a : Ev (p.a = q.a)
  · filter_upwards [hd, a] with _ g u
    exact Plug.ext u g
  have ne := ev_not.mpr a
  apply False.elim
  have ent : Ev (p.enter = q.enter) := by
    filter_upwards [hg, hd] with _ k l
    simp [Plug.enter, Plug.repeatTime, k, l]
  by_cases he : Ev p.gate.Emits
  · have je : Ev q.gate.Emits := (hg.and he).mono (fun e => e.1 ▸ e.2)
    have cen : Central (p.start 0) := by
      simp only [Central, Plug.start, sp_tx]
      exact (Near.const _).congr ((h.logic dial_zero he).mono Eq.symm)
    obtain ⟨t, g⟩ := cen.here
    have st : Ev (p.start 0 = q.start 0) := by
      filter_upwards [ent, h.logic dial_zero he, j.logic dial_zero je] with _ u v z
      rw [Plug.start, Plug.start, u, v, z]
    obtain ⟨r, b, nr, nb, hr, gr⟩ := h.logic_gen he g
    obtain ⟨r', b', nr', nb', hr', gr'⟩ := j.logic_gen je
      (g.close (.of_eq (d := unit) st) (by drum []))
    have sep : dir r ≠ dir r' := by
      have l : dist (dir (p.seat 0).2) (dir (q.seat 0).2) ≐ 1 :=
        dial_zero.style.logic_sep h j ne hg he
      exact sub_ne_zero.mp (((hr.map_nhds (dir_cont nr)).sub (hr'.map_nhds (dir_cont nr'))).shNZ
        (by simpa only [dist_eq_norm] using l))
    have dx := gr.paste (.small hx.symm (by drum []))
    have dy := (gr'.paste (.small hy.symm (by drum []))).right (.of_eq (st.mono Eq.symm))
    have gx := g.close (dx.close (by drum [])).symm (by drum [])
    exact not_double (plumb t).sliced nr' nr sep.symm nb' nb (w.null gx (dy.diff dx))
  · have e := ev_not.mpr he
    have sep : Real.sqrt s.b ≺ dist (p.back 0).1 (q.back 0).1 :=
      dial_zero.style.write_sep h j ne hg (e.mono (fun d => not_not.mp d))
    have tm : Ev ((p.stop 0) 0 = (q.stop 0) 0) := by
      filter_upwards [hg, e, ent] with _ g k l
      change p.leave = q.leave
      rw [sub_eq_iff_eq_add.mp (Plug.write_time k), sub_eq_iff_eq_add.mp (Plug.write_time (p := q) (g ▸ k)), l]
    have t := (hy.compV 0).trans ((Close.of_eq (tm.mono Eq.symm)).trans (hx.compV 0).symm)
    have d : sp y ≋[unit] sp x := by
      simpa only [Close, sp_sub] using w.speed.1.trans t.val
    have near := hx.spV.symm.trans (d.symm.trans hy.spV)
    simp only [Plug.stop, sp_tx] at near
    have : unit ≺ Real.sqrt s.b := by drum []
    exact sep.not_bound (near.distB.trans this.bound)

end Fits

/-! ## Sizes in ticks and periods

When the times are close, different paths cannot be in unrelated
bars; and they must be away from the origin. The same applies at
gates, since the bar length dominates the detour time of a gate leg.
-/

namespace SetUp

variable [UIdx] (r : SetUp)
include r
omit [SiteCore] [Deal]

lemma plenty : 2 * s.n ≤ s.N :=
  mul_le_mul_of_nonneg_right (le_trans (by decide) r.size) r.score.n_pos.le

lemma tap_mono : StrictMono s.tap := by
  intro i j g
  rw [tap_stride, tap_stride]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast g) r.stride_pos

lemma bar_tap : s.tap s.n = s.H := by simpa using r.tap_bar 1
lemma period_tap : s.tap s.N = s.P := by simpa using r.tap_shift 1

variable {t k : Tick}

lemma bands (t : Tick) :
    s.period t * s.N ≤ t.i ∧ t.i < s.period t * s.N + s.N :=
  (Int.ediv_eq_iff_of_pos r.score.N_pos).mp rfl

lemma periods (g : |t.i - k.i| ≤ s.n) :
    |s.period t - s.period k| ≤ 1 := by
  apply Int.le_of_lt_add_one
  apply lt_of_mul_lt_mul_right _ r.score.N_pos.le
  rw [← abs_of_pos r.score.N_pos, ← abs_mul, abs_of_pos r.score.N_pos, sub_mul]
  have := r.bands t
  have := r.bands k
  have := r.plenty
  rw [abs_le] at g
  rw [abs_lt]; omega

lemma rep_inj (g : |t.i - k.i| ≤ s.n) (e : s.rep t = s.rep k) :
    t = k := by
  have u := congrArg Tick.i e
  simp only [Score.rep, Score.shift_i, neg_mul] at u
  have h : |s.period t - s.period k| < 1 := by
    apply lt_of_mul_lt_mul_right _ r.score.N_pos.le
    rw [← abs_of_pos r.score.N_pos, ← abs_mul, abs_of_pos r.score.N_pos, sub_mul]
    have := r.plenty
    have := r.score.n_pos
    rw [abs_le] at g
    rw [abs_lt]; omega
  rw [abs_lt] at h
  have eq : s.period t = s.period k := by omega
  rw [← s.toScore.shift_rep t, eq, e, s.toScore.shift_rep]

lemma path_margin (h : s.Post t) (g : ¬t.row.Cycle) :
    s.period t * s.N + s.n < t.i ∧ t.i + s.n < s.period t * s.N + s.N := by
  rcases t with ⟨_|⟨p, z⟩, i⟩
  · exact (g trivial).elim
  rw [r.score.period_path h]
  have := r.score.post_bounds h
  have := r.score.center_bounds (Cord.bar_valid h.1) z
  have := r.length
  change _ < i ∧ i + _ < _
  omega

lemma path_in (h : s.Post t) (g : ¬t.row.Cycle) (e : s.Here t) {v}
    (d : |v - s.tap t.i| ≤ s.H) : v ∈ Ico 0 s.P := by
  have m := r.path_margin h g
  rw [r.score.period_zero.mpr e, zero_mul, zero_add, zero_add] at m
  have l := r.tap_mono m.1
  have u := r.tap_mono m.2
  rw [tap_add, r.bar_tap, r.period_tap] at u
  rw [r.bar_tap] at l
  rcases abs_le.mp d with ⟨_, _⟩
  constructor <;> linarith

lemma margin (h : s.Post t) (v : ℤ) (d : |t.i - v * s.N| ≤ s.n) : t.row.Cycle := by
  by_contra g
  have := r.path_margin h g
  rw [abs_le] at d
  rcases le_or_gt v (s.period t) with w | w
  · have := mul_le_mul_of_nonneg_right w r.score.N_pos.le
    omega
  · have e := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr w) r.score.N_pos.le
    rw [add_mul] at e
    omega

lemma abs_gap {i j} (d : |s.tap i - s.tap j| ≤ s.H) : |i - j| ≤ s.n := by
  rcases abs_le.mp d with ⟨_, _⟩
  have : i ≤ j + s.n := r.tap_mono.le_iff_le.mp (by rw [tap_add, r.bar_tap]; linarith)
  have : j ≤ i + s.n := r.tap_mono.le_iff_le.mp (by rw [tap_add, r.bar_tap]; linarith)
  rw [abs_le]; omega

end SetUp

lemma under_bar {x y : Hy ℝ} (d : x ≋[1] y) : Ev (|x - y| ≤ s.H) := by
  drum [d.val]

lemma coeval {i j : Hy ℤ} (d : s.tap i ≋[1] s.tap j) : Ev (|i - j| ≤ s.n) := by
  filter_upwards [under_bar d, ready] with _ g r using r.abs_gap g

lemma path_in {t : Hy Tick} {v : Hy ℝ} (h : Ev (s.Post t)) (g : Ev (¬t.row.Cycle))
    (e : Ev (s.Here t)) (d : v ≋[1] s.tap t.i) : Ev (v ∈ Ico 0 s.P) := by
  filter_upwards [ready, h, g, e, under_bar d] with _ r ht gt et dt using r.path_in ht gt et dt

lemma leave_early (p : Hy Plug) : p.leave ≋[s.e] s.tap p.tip.i := by
  have e : Ev (p.leave - s.tap p.tip.i = p.early) := by
    filter_upwards [ready] with _ r
    rw [p.leave_eq r]; ring
  exact Close.real.mpr (by drum [e, early_time p])

lemma leave_bar (p : Hy Plug) : p.leave ≋[1] s.tap p.tip.i :=
  (leave_early p).mono (by drum [])

namespace Fits

variable {p : Hy Plug} (h : Fits p)
include h

lemma drift : p.leave ≋[1] p.enter := Close.real.mpr h.duration.2.2

lemma gate_bar : p.enter ≋[1] s.tap p.gatePost.i := by
  have d : Ev (|s.tap p.tip.i - s.tap p.gatePost.i| = stride) := by
    filter_upwards [ready] with _ r
    unfold Plug.tip
    rcases p with ⟨_|_, _⟩
    · change |s.tap _ - s.tap (_+1)| = _
      rw [tap_add, tap_stride 1, Int.cast_one, one_mul, ←abs_sub_comm, add_sub_cancel_left,
        abs_of_pos r.stride_pos]
    · change |s.tap _ - s.tap (_-1)| = _
      rw [sub_eq_add_neg _ (1 : ℤ), tap_add, tap_stride (-1), Int.cast_neg, Int.cast_one, neg_one_mul,
        ←sub_eq_add_neg, sub_sub_cancel, abs_of_pos r.stride_pos]
  exact (h.drift.symm.trans (leave_bar p)).trans (Close.real.mpr (by drum [d]))

lemma sync {q : Hy Plug} (j : Fits q) (d : p.leave ≋[1] q.leave) :
    Ev (p.gate = q.gate ∧ p.d = q.d ∧ p.enter = q.enter) := by
  have gap := coeval (((leave_bar p).symm.trans d).trans (leave_bar q))
  filter_upwards [score, h.valid, j.valid, gap] with _ r hp hq g
  obtain ⟨u, v⟩ := r.post_spacing (r.terminal_spot hp p.d).corner.post
    (r.terminal_spot hq q.d).corner.post g
  have e : p.gate = q.gate := Bar.gate.inj u
  exact ⟨e, v, by simp only [Plug.enter, Plug.repeatTime, e, v]⟩

lemma cluster {q : Hy Plug} (j : Fits q) {θ : Hy ℝ} {x y : Hy (V 4)}
    (hx : x ≋[unit] p.stop 0) (hy : y ≋[unit] q.stop 0)
    (w : Fleeting θ x y) : Ev (p = q) := by
  have e : y 0 ≋[1] x 0 := Close.real.mpr w.short.shR
  have g := h.sync j ((((hx.compV 0).symm.mono (by drum [])).trans e.symm).trans
    ((hy.compV 0).mono (by drum [])))
  exact h.exclude_other j hx hy g.left g.right.left w

lemma cluster_gate {q : Hy Plug} (j : Fits q) : ¬ (p.leave ≋[unit] q.enter) := by
  intro d
  have e := h.sync j ((d.mono (by drum [])).trans j.drift.symm)
  have g := d.trans (.of_eq (e.mono (fun u => u.2.2.symm)))
  show False
  drum [g.val, h.duration.2.1]

end Fits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
