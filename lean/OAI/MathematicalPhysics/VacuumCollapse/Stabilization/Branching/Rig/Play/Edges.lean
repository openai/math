module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play.Stencils
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play

open scoped Names

open_stabilization_methods

/-!
# Testing positioned legs

Form physical-coordinate tests for the model scaffold and set up the
player data, in particular its edge generating functions by choice.
Check the tests to obtain solutions on each leg. Also check exterior
tests. Then transfer the solvers to chamber coordinates. We obtain:

* `Test.outer` and `Test.tiny`: exterior and short-journey comparisons.
* `Test.active`, `Test.near`: active near the player box on each leg,
  with sharp comparisons and uniqueness near the model.
* `Test.diff`: Jacobian comparison at mid leg.

See `Stencils` for cut coordinates.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open _root_.Set _root_.Filter SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Cyl (Fabric met gi)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Optic
local notation "Λ" => Budget.level 1

/-! ## Data and echo -/

namespace Env

variable (a : Env)

/-- Echo window chosen per leg. -/
def n (t : Tick) := a.center (a.p.stamp t)

def clock (t : Tick) := a.dial (a.n t)
def time (t : Tick) (k : Half) := a.p.stamp (t.tip k)

def scale (t : Tick) (k : Half) := (a.clock t).c (a.time t k)

open Classical in
def site (t : Tick) (k : Half) : Option Lift :=
  if a.s.Corner (t.tip k) then some (a.label (a.n t) (a.s.place (t.tip k))) else none

def tip (t : Tick) (k : Half) : Tip where
  x := a.spot (a.n t) (t.tip k)
  cut := (a.clock t).grow (a.time t k) (a.cut t k)
  u := (a.scale t k)⁻¹ • a.p.U t k
  T := (a.scale t k)⁻¹ • a.p.T (t.tip k)
  site := a.site t k

def leg (t : Tick) : Leg where
  row := a.tip t .future
  col := a.tip t .past
  e := (a.clock t).res (a.p.stamp t) (a.m.src t)
  L := a.s.L
  gain := a.p.gain t

def solution (l : Leg) (E : Hb.Ends → ℝ) :=
  ∃ J ≥ 8, l.Sol J a.B a.s.b a.s.r (met a.d.g) (met a.G) E

def player : Player where
  toDrum := a.p
  cut := a.cut
  E t := Classical.epsilon (a.solution (a.leg t))

/-- Model phase derivative at the endpoint in chamber coordinates. -/
def rayD (t : Tick) (v : Phase) : Phase :=
  phaseD (ray (gi a.d.g)) (a.p.stamp t) (a.m.src t) (a.p.stamp t.succ) v

-- Bookkeeping

lemma tip_sp (t : Tick) (k : Half) :
    sp (a.tip t k).x = a.scale t k • sp (a.p.z (t.tip k)) :=
  sp_tx ..

lemma scale_pos (t : Tick) (k : Half) : 0 < a.scale t k := Dial.pos ..

lemma linear_fst (t : Tick) (k : Half) (y : V 3) :
    ((a.tip t k).linear a.s.L (a.scale t k • y)).1 = (a.p.U t k ⬝ᵥ y) / a.s.L := by
  dsimp only [Tip.linear, tip]
  rw [smul_dotProduct, dotProduct_smul, inv_smul_smul₀ (a.scale_pos t k).ne']

lemma linear_T (t : Tick) (k : Half) (y : V 3) :
    (a.tip t k).T (a.scale t k • y) = a.p.T (t.tip k) y := by
  dsimp only [tip]
  rw [smul_apply, map_smul, inv_smul_smul₀ (a.scale_pos t k).ne']

lemma linear (t : Tick) (k : Half) (y : V 3) :
    (a.tip t k).linear a.s.L (a.scale t k • y) =
      ((a.p.U t k ⬝ᵥ y) / a.s.L, a.p.T (t.tip k) y) :=
  Prod.ext (a.linear_fst ..) (a.linear_T ..)

lemma gate (t : Tick) (k : Half) : (a.tip t k).site = none ↔ ¬ a.s.Corner (t.tip k) := by
  simp [tip, site]

lemma s_leg (t : Tick) : (a.leg t).s = (a.clock t).now (a.p.stamp t) := rfl
lemma t_leg (t : Tick) : (a.leg t).t = (a.clock t).now (a.p.stamp t.succ) := rfl

end Env

namespace Stage

variable {a : Env} (h : Stage a) {t : Tick} (ht : a.s.Leg t) (z : ℤ)
include h ht

lemma n_echo : a.n (a.s.shift z t) = a.n t - z := by
  rw [Env.n, h.stamp_shift ht.start, h.center_add]
  rfl

lemma tick_echo (k : Half) :
    (a.clock (a.s.shift z t)).tick (a.time (a.s.shift z t) k) =
      (a.clock t).tick (a.time t k) := by
  rw [Env.time, tip_shift, h.stamp_shift (post_tip ht k)]
  simp only [Env.clock, h.n_echo ht, Env.time, Dial.tick, Env.dial, Int.cast_sub]
  ring

lemma scale_echo (k : Half) : a.scale (a.s.shift z t) k = a.scale t k := by
  simp only [Env.scale, Dial.c, h.tick_echo ht]

lemma site_echo (k : Half) : a.site (a.s.shift z t) k = a.site t k := by
  unfold Env.site
  have he : a.s.Corner ((a.s.shift z t).tip k) ↔ a.s.Corner (t.tip k) := by
    rw [tip_shift, Score.corner_shift]
  by_cases hc : a.s.Corner (t.tip k)
  · rw [ite_eq_left (he.mpr hc), ite_eq_left hc, tip_shift, h.n_echo ht, Score.place_shift, Env.label,
      ← Score.shift_add, add_comm z, sub_add_cancel]
    rfl
  · rw [ite_eq_right (he.not.mpr hc), ite_eq_right hc]

lemma tip_echo (k : Half) : a.tip (a.s.shift z t) k = a.tip t k := by
  let b := a.s.shift z t
  have he : (a.clock b).c (a.time b k) = (a.clock t).c (a.time t k) :=
    h.scale_echo ht z k
  have hg : (a.clock b).grow (a.time b k) = (a.clock t).grow (a.time t k) := by
    funext p
    simp only [Dial.grow, he]
  have hx : a.spot (a.n b) (b.tip k) = a.spot (a.n t) (t.tip k) := by
    change tx (-a.scale b k) (a.scale b k • sp (a.p.z (b.tip k))) = _
    dsimp only [b]
    rw [h.scale_echo ht, tip_shift, h.sp_shift (post_tip ht k)]
    rfl
  unfold Env.tip
  dsimp only [b] at hg hx
  rw [hx, hg, h.cut_echo ht, h.scale_echo ht, h.drum.echo_U ht, tip_shift,
    h.drum.echo_T (post_tip ht k), h.site_echo ht]

lemma leg_echo : a.leg (a.s.shift z t) = a.leg t := by
  have he : (a.clock (a.s.shift z t)).tick (a.p.stamp (a.s.shift z t)) =
      (a.clock t).tick (a.p.stamp t) := h.tick_echo ht z .future
  simp only [Env.leg, h.tip_echo ht, Dial.res, he, h.wick.echo ht, h.drum.echo_gain ht]

lemma E_echo : a.player.E (a.s.shift z t) = a.player.E t := by
  simp only [Env.player, h.leg_echo ht]

/-! ## Bookkeeping on leg tests -/

omit ht in
lemma tip_coord (k : Half) (y : V 3) :
    (a.tip t k).cut.coord (sp (a.tip t k).x + a.s.r • (a.scale t k • y)) =
      (a.u t k y / a.s.L, a.p.T (t.tip k) y) := by
  rw [a.tip_sp, smul_comm, ← smul_add, ← h.cut_at]
  exact Dial.grow_coord ..

omit ht in
lemma tip_gate {k} (hn : (a.tip t k).site = none) (y : V 3) :
    (a.tip t k).cut.coord (sp (a.tip t k).x + a.s.r • y) =
      (a.tip t k).linear a.s.L y := by
  obtain ⟨z, rfl⟩ : ∃ z, y = a.scale t k • z :=
    ⟨_, (smul_inv_smul₀ (a.scale_pos t k).ne' y).symm⟩
  rw [h.tip_coord, a.linear, Env.u, ite_eq_right ((a.gate ..).mp hn), dotProductB_apply]

lemma tip_hit {k} (i) (hi : (a.tip t k).site = some i) :
    a.d.big i ∧ (a.tip t k).x = (a.d.vertex i).x ∧
      ∃ N, rad N = 1 ∧ (a.tip t k).u = (a.d.vertex i).pitch N ∧
        ∀ y, (a.tip t k).cut.coord (sp (a.tip t k).x + a.s.r • y) =
          (a.H i.1 k N ((a.d.vertex i).plane y) / a.s.L, (a.tip t k).T y) := by
  by_cases hc : a.s.Corner (t.tip k)
  · dsimp only [Env.tip, Env.site] at hi
    rw [ite_eq_left hc] at hi
    cases hi
    refine ⟨h.labels.mapsTo ((Score.spot_shift ..).mpr (h.good.score.place_spot hc)),
      (h.tip_x hc _).symm, _, h.drum.unit ht hc, (h.tip_pitch ht hc _).symm, fun y => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z, y = a.scale t k • z :=
      ⟨_, (smul_inv_smul₀ (a.scale_pos t k).ne' y).symm⟩
    rw [h.tip_coord, a.linear_T, h.tip_plane hc, h.tip_pulse hc]
    change _ = (a.pulse _ k _ (seam _ ((a.scale t k)⁻¹ • (a.scale t k • z))) / _, _)
    rw [inv_smul_smul₀ (a.scale_pos t k).ne', Env.u, ite_eq_left hc]
    rfl
  · rw [(a.gate ..).mpr hc] at hi
    contradiction

lemma tip_miss {i} (hi : a.s.Spot i) {k}
    (hne : (a.tip t k).site ≠ some (a.label (a.n t) i)) :
    a.s.place (t.tip k) ≠ i := by
  rintro rfl
  rcases (post_tip ht k).cases with hc | ⟨r, _, n, he⟩
  · apply hne
    dsimp only [Env.tip, Env.site]
    rw [ite_eq_left hc]
  · rw [he, h.good.score.place_gate] at hi
    exact a.s.not_corner_gate r n hi.corner

lemma span : a.p.span t = uIcc (a.p.stamp t) (a.p.stamp t.succ) :=
  (uIcc_of_le (h.drum.lt ht).le).symm

lemma span_end : a.p.stamp t.succ ∈ a.p.span t := ⟨(h.drum.lt ht).le, le_rfl⟩

lemma span_time (k : Half) : a.time t k ∈ a.p.span t := by
  cases k
  · exact h.span_end ht
  · exact ⟨le_rfl, (h.drum.lt ht).le⟩

lemma span_world : Icc (a.leg t).s (a.leg t).t = uIcc (a.leg t).s (a.leg t).t :=
  (uIcc_of_le ((a.clock t).mono (h.drum.lt ht)).le).symm

variable {u : ℝ}

omit h ht in
lemma span_now (hu : u ∈ a.p.span t) :
    (a.clock t).now u ∈ Icc (a.leg t).s (a.leg t).t :=
  ⟨(a.clock t).mono.monotone hu.1, (a.clock t).mono.monotone hu.2⟩

lemma span_pit (hu : u ∈ a.p.span t) :
    rad (a.m.state a.p (gi a.d.g) t u).1 ≤ 0.113 := by
  rw [h.span ht] at hu
  simpa [pit, Wick.state] using (h.wick.through ht).mem u hu

lemma span_through (hu : u ∈ a.p.span t) :
    Through (gi a.d.g) Player.arena (a.p.stamp t) (a.m.src t) u := by
  rw [h.span ht] at hu
  exact ((h.wick.through ht).sub hu).mono pit_arena

omit ht in
lemma clock_model (t : Tick) : Sync (a.clock t) a.d.g := h.model.sync _

omit ht in
lemma clock_actual (t : Tick) : Sync (a.clock t) a.G := h.actual.sync _

variable [ChangeAPI]

lemma leg_model (hu : u ∈ a.p.span t) :
    (a.leg t).model (met a.d.g) ((a.clock t).now u) =
      (a.clock t).res u (a.m.state a.p (gi a.d.g) t u) :=
  (h.clock_model t).ray_eq (h.span_through ht hu)

lemma leg_final :
    (a.leg t).model (met a.d.g) (a.leg t).t =
      (a.clock t).res (a.p.stamp t.succ) (a.m.dst a.p (gi a.d.g) t) :=
  h.leg_model ht (h.span_end ht)

lemma leg_proj (hu : u ∈ a.p.span t) :
    normed ((a.leg t).model (met a.d.g) ((a.clock t).now u)) =
      (a.clock t).proj u (a.m.proj a.p (gi a.d.g) t u) :=
  (h.clock_model t).proj_eq (h.span_through ht hu)

end Stage

lemma Env.tip_state (a : Env) (t : Tick) (k : Half) (b : ℝ) :
    (sp (a.tip t k).x, b • (a.tip t k).u) =
      (a.clock t).res (a.time t k) (sp (a.p.z (t.tip k)), b • a.p.U t k) := by
  rw [a.tip_sp, Dial.res_apply]
  exact Prod.ext rfl (smul_comm ..)

/-! ## Verifying the tests -/

namespace Test

variable {a : Hy Env} {M : ℝ} (h : Test a M) {t : Hy Tick}
  (ht : Ev (a.s.Leg t))
include h ht

omit ht in
lemma mild_start (t : Hy Tick) : Mild (a.clock t) (a.p.stamp t) := h.centered _

lemma mild_end : Mild (a.clock t) (a.p.stamp t.succ) :=
  (h.mild_start t).add (h.wick.duration ht)

lemma mild {u : Hy ℝ} (hu : Ev (u ∈ a.p.span t)) :
    Mild (a.clock t) u := by
  refine (h.mild_start t).interval (h.mild_end ht) ?_
  filter_upwards [h.stage, ht, hu] with i hi ht hu
  rwa [← hi.span ht]

lemma scale (k : Hy Half) : a.scale t k ≐[Λ] 1 := by
  have hu : Ev (a.time t k ∈ a.p.span t) := by
    filter_upwards [h.stage, ht] with i hi ht using hi.span_time ht k
  exact (h.mild ht hu).mag

lemma duration : (a.leg t).t - (a.leg t).s ≐[Λ] a.p.duration t :=
  (h.mild_start t).span (h.mild_end ht)

lemma duration_pos : Ev (0 < a.p.duration t) := by
  filter_upwards [h.stage, ht] with i hi ht using sub_pos.mpr (hi.drum.lt ht)

lemma length_pos : Ev (0 < (a.leg t).t - (a.leg t).s) := by
  filter_upwards [h.stage, ht] with i hi ht using
    sub_pos.mpr ((a.clock t).mono (hi.drum.lt ht))

lemma length : Ev (a.s.b^500 ≤ (a.leg t).t - (a.leg t).s) := by
  have hd : Ev (a.s.b^2 ≤ a.p.duration t) := by
    filter_upwards [h.stage, ht] with i hi ht using hi.wick.duration ht
  ugrow [hd, h.duration ht, h.length_pos ht, h.base, h.tune.bend]

lemma gain_pos : Ev (0 < a.p.gain t) := by
  filter_upwards [h.stage, ht] with i hi ht using hi.drum.gain_pos ht

lemma gain : a.p.gain t ≐ 1 := by
  have hb : Ev (M⁻¹ ≤ a.p.gain t ∧ a.p.gain t ≤ M) := by
    filter_upwards [h.drum.gain, ht] with i hi ht using hi t ht
  ugrow [hb, h.M_min]

lemma tip_spans_res (k : Hy Half) (y : Hy (V 3)) :
    Ev (‖a.scale t k • y‖ ≤ a.B * ‖(a.tip t k).linear a.s.L (a.scale t k • y)‖) := by
  simp only [Env.linear]
  have hy := (h.drum.tip ht k).lower y
  unfold Drum.lin at hy
  vgrow [hy, h.L, h.scale ht k, h.huge, h.pos]

lemma tip_good (k : Hy Half) :
    Ev ((a.tip t k).Good a.B a.s.r a.d a.H a.s.L k) := by
  have hi := h.drum.tip ht k
  have hu : Ev (‖(a.tip t k).u‖ ≤ a.B) := by
    dsimp only [Env.tip]
    vgrow [hi.U, h.scale ht k, h.pos, h.huge]
  have hT : Ev (‖(a.tip t k).T‖ ≤ a.B) := by
    dsimp only [Env.tip]
    vgrow [hi.T, h.scale ht k, h.pos, h.huge]
  have hs : Ev (∀ y, ‖a.scale t k • y‖ ≤ a.B * ‖(a.tip t k).linear a.s.L (a.scale t k • y)‖) :=
    ev_forall.mpr (h.tip_spans_res ht k)
  filter_upwards [h.stage, ht, hu, hT, hs, h.global_ok ht k] with i h ht hu hT hs hg
  refine ⟨hu, hT, fun y => ?_, Dial.grow_global _ _ hg.cut, h.tip_gate, h.tip_hit ht⟩
  simpa only [smul_inv_smul₀ (a.scale_pos t k).ne'] using hs ((a.scale t k)⁻¹ • y)

omit ht in
lemma transfer_small {u : Hy ℝ} (hu : Mild (a.clock t) u) {e f : Hy Phase}
    (he : Ev (dist e f ≤ a.s.r / a.s.b ^ 4000)) :
    Ev (dist ((a.clock t).res u e) ((a.clock t).res u f) ≤ a.s.r / a.s.b ^ 5000) := by
  vgrow [hu.res_dist e f, he, h.base, h.width, h.tune.bend]

lemma initial :
    Ev (dist (a.leg t).e (sp (a.leg t).row.x, (a.leg t).row.u) ≤ a.s.r / a.s.b ^ 5000) := by
  have he : Ev (dist (a.m.src t) (sp (a.p.z t), a.p.U t .future) ≤ a.s.r / a.s.b ^ 4000) := by
    filter_upwards [h.stage, ht] with i hi ht using hi.wick.start ht
  filter_upwards [h.transfer_small (h.mild_start t) he] with i hi
  have hs := a.tip_state t .future 1
  rw [one_smul, one_smul] at hs
  dsimp only [Env.leg]
  rw [hs]
  exact hi

variable [ChangeAPI]

lemma final :
    Ev (dist ((a.leg t).model (met a.d.g) (a.leg t).t)
      (sp (a.leg t).col.x, (a.leg t).gain⁻¹ • (a.leg t).col.u) ≤ a.s.r / a.s.b ^ 5000) := by
  have he : Ev (dist (a.m.dst a.p (gi a.d.g) t)
      (sp (a.p.z t.succ), (a.p.gain t)⁻¹ • a.p.U t .past) ≤ a.s.r / a.s.b ^ 4000) := by
    filter_upwards [h.stage, ht] with i hi ht using hi.wick.finish ht
  filter_upwards [h.stage, ht, h.transfer_small (h.mild_end ht) he] with i hi ht hh
  rw [hi.leg_final ht]
  dsimp only [Env.leg]
  rw [a.tip_state]
  exact hh

lemma lens :
    Ev (∀ v : V 3, (a.leg t).e.2 ⬝ᵥ v = 0 →
      ((a.leg t).t - (a.leg t).s) * ‖v‖ ≤
        a.B * ‖(phaseD (ray (met a.d.g)) (a.leg t).s (a.leg t).e (a.leg t).t (0, v)).1‖) := by
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  let y : Hy (V 3) := (a.clock t).c (a.p.stamp t) • v
  have hy : Ev ((a.m.src t).2 ⬝ᵥ y = 0) := by
    filter_upwards [hv] with i hv
    dsimp only [Env.leg] at hv
    rw [Dial.res_apply, smul_dotProduct] at hv
    dsimp only [y]
    rw [ dotProduct_smul,
      (smul_eq_zero.mp hv).resolve_left (inv_ne_zero ((a.clock t).pos _).ne'), smul_zero]
  have yn : ‖y‖ ≐[Λ] ‖v‖ := by
    unfold y
    vgrow [(h.mild_start t).mag]
  have hl : Ev (((a.leg t).t - (a.leg t).s) * ‖v‖ ≤
      a.B * ‖(a.clock t).c (a.p.stamp t.succ) • (a.rayD t (0, y)).1‖) := by
    unfold Env.rayD
    vgrow [h.wick.lens ht hy, h.duration ht, (h.mild_end ht).mag, yn, h.huge, h.pos]
  filter_upwards [h.stage, ht, hl] with i hi ht hl
  have hd := (hi.clock_model t).rayD ((hi.wick.through ht).mono pit_arena) (0, y)
  have hv : (a.clock t).res (a.p.stamp t) (0, y) = (0, v) := by
    dsimp only [y]
    rw [Dial.res_apply, smul_zero, inv_smul_smul₀ ((a.clock t).pos _).ne']
  rw [hv] at hd
  rw [Env.s_leg, Env.t_leg]
  dsimp only [Env.leg]
  rw [hd, Dial.res_apply]
  exact hl

omit [ChangeAPI] in
lemma clear :
    Ev (∀ u ∈ a.p.span t, ∀ i, a.s.Spot i → a.s.place t ≠ i → a.s.place t.succ ≠ i →
      a.s.b ^ 500 ≤ ‖(a.clock t).event u (a.m.state a.p (gi a.d.g) t u).1 -
        (a.d.vertex (a.label (a.n t) i)).x‖) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_forall.mpr fun i =>
    ev_imp.mpr fun hi => ev_imp.mpr fun hn => ev_imp.mpr fun hn' => ?_
  have hc : Ev (a.s.b ^ 450 ≤ dist (tx u (a.m.state a.p (gi a.d.g) t u).1) (a.p.z i)) := by
    filter_upwards [h.stage, ht, hu, hi, hn, hn'] with j ha ht hu hi hn hn' using
      ha.wick.clear ht _ hu _ hi hn hn'
  exact h.spot_gap hi (h.mild ht hu) (by ugrow [h.tune.bend]) (by ugrow [hc, h.tune.bend, h.base])

lemma test : Ev ((a.leg t).Test a.B a.s.b a.s.r a.d a.H) := by
  have hs : Ev (Sync (a.clock t) a.d.g) := h.stage.mono (Stage.clock_model · t)
  have ha : Ev (Through (gi a.d.g) Player.arena (a.p.stamp t) (a.m.src t)
      (a.p.stamp t.succ)) := by
    filter_upwards [h.stage, ht] with i hi ht using (hi.wick.through ht).mono pit_arena
  have hw := h.through_window hs (h.mild_start t) (h.mild_end ht) ha
  filter_upwards [h.stage, ht, h.length ht, h.margin h.L_pos h.L,
    h.margin (h.gain_pos ht) (by ugrow [h.gain ht]),
    h.tip_good ht Half.future, h.tip_good ht Half.past, hw, h.initial ht, h.final ht, h.lens ht,
    h.clear ht] with j ha ht hl hs hg hr hc hw hi hf he hx
  refine ⟨hl, hs, hg, hr, hc, hw, hi, hf, ?_, he⟩
  intro v hv i hbig hn hn'
  rw [ha.span_world ht, Env.s_leg, Env.t_leg] at hv
  obtain ⟨u, hu, rfl⟩ := (a.clock t).covers hv
  obtain ⟨i, hi, rfl⟩ := ha.cover (a.n t) i hbig
  rw [← ha.span ht] at hu
  rw [ha.leg_model ht hu, Dial.res_apply]
  exact hx u hu i hi (ha.tip_miss ht hi (k := .future) hn) (ha.tip_miss ht hi (k := .past) hn')

lemma sol : Ev (a.solution (a.leg t) (a.player.E t)) := by
  filter_upwards [h.stage, h.test ht] with i hi ht
  obtain ⟨J, hJ, ph, F, hp⟩ := hi.power
  obtain ⟨E, hE⟩ := hp.edge _ ht
  exact Classical.epsilon_spec (show ∃ E, a.solution (a.leg t) E from ⟨E, J, hJ, hE⟩)

end Test

/-! ## Compactness of centered model rays -/

def Env.recenter (a : Env) (u : ℝ) : Met := shift u (gi a.d.g)

lemma Env.recenter_ray (a : Env) (u : ℝ) (e : Phase) (v : ℝ) :
    ray (a.recenter u) 0 e (v-u) = ray (gi a.d.g) u e v := by
  rw [Env.recenter, ray_shift, zero_add, sub_add_cancel]

structure ModelLimit (a : Hy Env) (u : Hy ℝ) (g : Met) : Prop where
  vertical (t) : g (tx t 0) 0 0 < 0
  plus : Plus uf (fun i => (@a i).recenter (@u i)) (fun _ => Corr.unit) g Player.arena

lemma Test.limit {a : Hy Env} {M : ℝ} (h : Test a M) (u : Hy ℝ) :
    ∃ g, ModelLimit a u g := by
  obtain ⟨g, hr, hv, ht⟩ := h.soft u
  refine ⟨g, hv, plus_of_tends ?_ (fun _ hz => (ht _ hz).of_le (by decide))⟩
  refine ⟨arena_open, hr, fun z hz => ?_, fun _ hz => (ht _ hz).of_le (by decide)⟩
  filter_upwards [tendsto_fst.eventually h.stage,
    tendsto_snd.eventually (arena_open.eventually_mem hz)]
    with y hy hm
  exact (regular_shift _).mpr (hy.model.safe _ ((arena_shift ..).mp hm))

def lane : Set (V 4) := {z | rad (sp z) ≤ 0.115}

lemma lane_arena : lane ⊆ Player.arena := fun _ hz =>
  lt_of_le_of_lt hz (by norm_num : (0.115:ℝ) < 0.116)

lemma launch_shadow {e : Hy Phase} (hx : Ev (rad e.1 ≤ 1)) (hn : Ev (rad e.2 = 1)) :
    ∃ e₀, Near (𝓝 e₀) e ∧ e₀.2 ≠ 0 := by
  have hb : Ev (‖e‖ ≤ 1) := by
    filter_upwards [hx, hn] with i hx hn
    exact max_le ((norm_le_rad _).trans hx) ((norm_le_rad _).trans hn.le)
  obtain ⟨e₀, he⟩ := exists_near_of_norm_le hb
  have hr := (he.snd.map_nhds continuous_rad.continuousAt).eq_of_const hn
  exact ⟨e₀, he, rad_pos_iff.mp (by rw [hr]; exact one_pos)⟩

lemma Test.lane_shadow {a : Hy Env} {M : ℝ} (h : Test a M)
    {u v : Hy ℝ} {e : Hy Phase} (hl : v-u ≲ 1)
    (hn : Ev (rad e.2 = 1)) (ht : Ev (Through (gi a.d.g) lane u e v)) :
    ∃ f, Near (𝓝 f) (ray (gi a.d.g) u e v) ∧ f.2 ≠ 0 := by
  obtain ⟨g, hg⟩ := h.limit u
  have hx : Ev (rad e.1 ≤ 1) := by
    filter_upwards [ht] with i ht
    have h1 := ht.start
    simp [lane] at h1
    exact h1.trans (by norm_num)
  obtain ⟨e₀, he, he'⟩ := launch_shadow hx hn
  obtain ⟨t, ht'⟩ := shadow (x := v-u) (by vgrow [hl])
  obtain ⟨C, hC, hb⟩ := ht'.bounded
  let K := (fun q : ℝ × V 3 => tx q.1 q.2) '' (Icc (-C) C ×ˢ {x | rad x ≤ 0.115})
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_rad_le _)).image
    (continuous_fst.tx continuous_snd)
  have hs : K ⊆ Player.arena := by
    rintro _ ⟨⟨_, x⟩, hy, rfl⟩
    apply lane_arena
    simpa only [lane, mem_ofPred_eq, sp_tx] using hy.2
  have hi : Ev (Through (a.recenter u) K 0 e (v-u)) := by
    filter_upwards [ht, hb] with i htr hb
    have hy : Through (a.recenter u) lane 0 e (v-u) := by
      rwa [Env.recenter, through_shift (W := lane) _ (by simp [lane, sp_add]), zero_add,
        sub_add_cancel]
    refine ⟨hy.lives, fun w hw => ⟨(w, _), ⟨?_, ?_⟩, rfl⟩⟩
    · exact uIcc_subset_Icc ⟨neg_nonpos.mpr hC.le, hC.le⟩ (abs_le.mp hb.le) hw
    · simpa [lane] using hy.mem w hw
  have hj := hg.plus.toLite.through_compact hK hs (Near.const 0) he ht' he' hi.frequently
  refine ⟨_, ?_, hj.lives.finish.2⟩
  have hh := hg.plus.toLite.tendsto_ray (hj.mono hs) (Near.const 0) he ht'
  exact hh.congr (fun _ => Env.recenter_ray ..)

lemma normed_dist {e f : Hy Phase} {f₀ : Phase} (hn : f₀.2 ≠ 0) (hf : Near (𝓝 f₀) f)
    (he : dist e f ≺ 1) : dist (normed e) (normed f) ≲ dist e f := by
  have he' : Near (𝓝 f₀) e :=
    hf.trans_dist (near_zero_iff.mpr (by simpa only [dist_comm] using he))
  obtain ⟨K, t, ht, hK⟩ := (cd_normed hn).exists_lipschitzOnWith
  have hb : Ev (dist (normed e) (normed f) ≤ K * dist e f) := by
    filter_upwards [he'.mem ht, hf.mem ht] with i he hf using hK.dist_le_mul _ he _ hf
  vgrow [hb]

lemma Dial.pull (d : Dial) (u v : ℝ) (e : Phase) :
    d.res v (Cyl.resize (-(v-u)) e) = d.res u e := by
  simp only [res, Cyl.resizeL_apply, Cyl.resize, smul_smul, ← Real.exp_add, tick]
  rw [show -(v + d.add) + - -(v-u) = -(u+d.add) by ring,
    show v + d.add + -(v-u) = u+d.add by ring]

lemma Dial.rad (d : Dial) (u : ℝ) (e : Phase) :
    SmoothBranching.rad (d.res u e).2 = (d.c u)⁻¹ * SmoothBranching.rad e.2 := by
  rw [Dial.res_apply, rad_smul, abs_of_pos (inv_pos.mpr (d.pos u))]

/-! ## Outer tests on actual rays -/

namespace Test

variable {a : Hy Env} {M : ℝ} (h : Test a M) {u v : Hy ℝ} {e : Hy Phase}
  (hn : Ev (rad e.2 = 1))
  (ht : Ev (Through (gi a.G) Player.inner u e v))
include h

lemma radial {d : Hy Dial} (hu : Mild d u) (hn : Ev (rad e.2 = 1)) :
    Ev (rad (d.res u e).2 ∈ Icc a.B⁻¹ a.B) := by
  have he : Ev (rad (d.res u e).2 = (d.c u)⁻¹) := by
    filter_upwards [hn] with i hn
    rw [Dial.rad, hn, mul_one]
  exact h.margin (by ugrow [he, Mild.pos d u]) (by ugrow [he, hu.mag])

variable [ChangeAPI]
include hn ht

lemma local_ray (hl : Ev (|v-u| ≤ a.s.r / a.s.b ^ 95000000)) :
    dist (ray (gi a.G) u e v) (Cyl.resize (-(v-u)) e) ≺ 1 := by
  let d : Hy Dial := a.dial (a.center u)
  have hu : Mild d u := h.centered u
  have hv : Mild d v := hu.add (by ugrow [hl, h.tune.width, h.tune.bend])
  have hs : Ev (Sync d a.G) := h.stage.mono fun ha => ha.actual.sync _
  have ha : Ev (Through (gi a.G) Player.arena u e v) := ht.mono fun ht => ht.mono inner_arena
  have hw := h.through_window hs hu hv ha
  have hl' : Ev (|d.now v - d.now u| ≤ a.s.r / a.s.b ^ 100000000) := by
    ugrow [hl, hu.span hv, h.tune.bend, h.base, h.width]
  have hd : Ev (dist (d.res v (ray (gi a.G) u e v)) (d.res v (Cyl.resize (-(v-u)) e)) ≤
      a.s.b ^ (0.1 : ℝ)) := by
    filter_upwards [hs, ha, h.stage, h.radial hu hn, hw, hl'] with i hs ha hi hr hw hl
    obtain ⟨_, _, _, _, hp⟩ := hi.power
    rw [d.pull, ← hs.ray_eq ha]
    exact hp.local_flight _ _ _ hr hw hl
  vgrow [hd, hv.res_dist (ray (gi a.G) u e v) (Cyl.resize (-(v-u)) e), h.tune.bend, h.base]

lemma tiny_unit (hl : Ev (|v-u| ≤ a.s.r / a.s.b ^ 95000000)) :
    dist (pRay (gi a.G) u e v) (normed e) ≺ 1 := by
  have hx : Ev (rad e.1 ≤ 1) := by
    filter_upwards [ht] with i ht
    have h1 := ht.start
    simp [Player.inner] at h1
    exact h1.le.trans (by norm_num)
  obtain ⟨e₀, he, hne⟩ := launch_shadow hx hn
  have hl' : Near (𝓝 0) (-(v-u)) :=
    near_zero_iff.mpr (by ugrow [hl, h.tune.width, h.tune.bend])
  have hd : Near (𝓝 e₀) (Cyl.resize (-(v-u)) e) := by
    have hc : Continuous (fun x : ℝ × Phase => Cyl.resize x.1 x.2) := by
      unfold Cyl.resize
      fun_prop
    simpa [Cyl.resize] using (hl'.prodMk he).map_nhds hc.continuousAt
  have hr : Near (𝓝 e₀) (ray (gi a.G) u e v) :=
    hd.trans_dist (near_zero_iff.mpr <| by simpa only [dist_comm] using h.local_ray hn ht hl)
  have hc := (diff_normed hne).continuousAt
  apply near_zero_iff.mp
  simpa only [pRay, dist_self] using (hr.map_nhds hc).dist (he.map_nhds hc)

omit hn in
lemma tiny (hl : Ev (|v-u| ≤ a.s.r / a.s.b ^ 95000000)) :
    dist (pRay (gi a.G) u e v) (normed e) ≺ 1 := by
  simpa only [pRay_normed, normed_normed] using h.tiny_unit (e := normed e)
    (ht.mono fun ht => rad_normed ht.lives.start.2)
    (ht.mono fun ht => through_normed.mpr ht) hl

variable (ho : Ev (a.player.Outside a.s (gi a.G) u e v))
  {n : Hy ℤ} (hu : Mild (a.dial n) u) (hv : Mild (a.dial n) v)
include ho hu hv

omit hn in
lemma outer_clear :
    Ev (∀ t ∈ uIcc ((a.dial n).now u) ((a.dial n).now v),
      Optic.clear a.d (a.s.r / a.s.b ^ 90000000)
        (tx t (ray (met a.G) ((a.dial n).now u) ((a.dial n).res u e) t).1)) := by
  have hc : Ev (∀ w ∈ uIcc u v, ∀ i, a.s.Spot i →
      a.s.r / a.s.b ^ 90000000 ≤
        ‖(a.dial n).event w (ray (gi a.G) u e w).1 - (a.d.vertex (a.label n i)).x‖) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ev_forall.mpr fun i =>
      ev_imp.mpr fun hi => h.spot_gap hi (hu.interval hv hw) ?_ ?_
    · ugrow [h.tune.width, h.tune.bend, h.base]
    · have hd : Ev (a.s.r / a.s.b ^ 91000000 ≤ dist (tx w (ray (gi a.G) u e w).1) (a.p.z i)) := by
        filter_upwards [ho, hw, hi] with j ho hw hi using ho w hw i hi
      ugrow [hd, h.width, h.base, h.tune.bend]
  filter_upwards [hc, h.stage, ht] with j hc ha ht t hj i hi
  obtain ⟨w, hw, rfl⟩ := (a.dial n).covers hj
  obtain ⟨i, hi', rfl⟩ := ha.cover n i hi
  rw [(ha.actual.sync n).event_eq ((ht.mono inner_arena).sub hw)]
  exact hc w hw i hi'

/-- Physical model value while playing an exterior ray. -/
def counter (a : Env) (d : Dial) (u : ℝ) (e : Phase) (w : ℝ) :=
  ray (met a.d.g) (d.now u) (d.res u e) (d.now w)

structure Outer (a : Env) (d : Dial) (u : ℝ) (e : Phase) (v : ℝ) : Prop where
  lives : Lives (met a.d.g) (d.now u) (d.res u e) (d.now v)
  near {w} : w ∈ uIcc u v →
    dist (d.res w (ray (gi a.G) u e w)) (counter a d u e w) ≤ a.s.b ^ 100000

lemma outer_phys : Ev (Outer a (a.dial n) u e v) := by
  have hs : Ev (Sync (a.dial n) a.G) := h.stage.mono fun ha => ha.actual.sync n
  have hw := h.through_window hs hu hv (ht.mono fun ht => ht.mono inner_arena)
  filter_upwards [h.stage, hs, hw, h.radial hu hn, h.outer_clear ht ho hu hv, ht]
    with j ha hs hw hr hc ht
  obtain ⟨_, _, _, _, hp⟩ := ha.power
  refine ⟨(hp.outer _ _ _ hr hw hc).1.lives, fun {w} hj => ?_⟩
  have hm := (a.dial n).mono.monotone.mapsTo_uIcc hj
  rw [← hs.ray_eq ((ht.mono inner_arena).sub hj)]
  exact (hp.outer _ _ _ hr (hw.sub hm) (fun _ hk => hc _ (uIcc_subset_uIcc_left hm hk))).2

lemma outer_lane :
    Ev (Through (gi a.d.g) lane u e v) := by
  let d : Hy Dial := a.dial n
  have hp : Ev (Outer a d u e v) := h.outer_phys hn ht ho hu hv
  have hm : Ev (∀ w ∈ uIcc u v, rad ((d.c w)⁻¹ • (counter a d u e w).1) < 0.115) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
    have hx : Ev (rad (ray (gi a.G) u e w).1 ≤ 0.114) := by
      filter_upwards [ht, hw] with j ht hw
      exact le_of_lt (by simpa [Player.inner] using ht.mem w hw)
    have he : Ev (dist (counter a d u e w).1 (d.c w • (ray (gi a.G) u e w).1) ≤
        a.s.b ^ 100000) := by
      filter_upwards [hp, hw] with j hp hw
      have h1 := hp.near hw
      rw [Dial.res_apply] at h1
      rw [dist_comm]
      exact le_trans (le_max_left ..) h1
    exact Mild.return_ball (d := d) (hu.interval hv hw) (by norm_num) hx
      (by vgrow [he, h.tune.bend])
  have hs : Ev (Sync d a.d.g) := h.stage.mono fun ha => ha.model.sync n
  filter_upwards [hs, hp, hm] with j hs hp hm
  have ha : Through (gi a.d.g) Player.arena u e v := by
    refine hs.through.mp ⟨hp.lives, fun t hj => ?_⟩
    obtain ⟨w, hw, rfl⟩ := d.covers hj
    have hx := d.event_mem w ((hm w hw).trans (by norm_num))
    rw [Dial.event, smul_inv_smul₀ (d.pos w).ne'] at hx
    exact hx
  refine ⟨ha.lives, fun w hw => ?_⟩
  have hx := hm w hw
  rw [counter, hs.ray_eq (ha.sub hw), Dial.res_apply, inv_smul_smul₀ (d.pos w).ne'] at hx
  simpa [lane] using hx.le

omit hu hv in
lemma outer_unit (hl : v-u ≲ 1) :
    Ev (Through (gi a.d.g) Player.arena u e v ∧
      dist (pRay (gi a.G) u e v) (pRay (gi a.d.g) u e v) ≤ a.s.b ^ 90000) := by
  let z : Hy ℤ := a.center u
  have hu : Mild (a.dial z) u := h.centered u
  have hv := hu.add hl
  have hg := h.outer_lane hn ht ho hu hv
  refine ev_and.mpr ⟨hg.mono (fun h => h.mono lane_arena), ?_⟩
  let r : Hy Phase := ray (gi a.G) u e v
  let s : Hy Phase := ray (gi a.d.g) u e v
  have hd : Ev (dist ((a.dial z).res v r) ((a.dial z).res v s) ≤ a.s.b ^ 100000) := by
    filter_upwards [hg, h.stage, h.outer_phys hn ht ho hu hv] with i hg ha hp
    dsimp only [s]
    rw [← (ha.model.sync z).ray_eq (hg.mono lane_arena)]
    exact hp.near right_mem_uIcc
  obtain ⟨s₀, hs, hs'⟩ := h.lane_shadow hl hn hg
  have he : dist r s ≺[Λ] a.s.b ^ 90000 := by vgrow [hd, hv.res_dist r s, h.tune.bend, h.base]
  have hb := normed_dist (e := r) (f := s) hs' hs (by vgrow [he, h.tune.bend])
  change Ev (dist (normed r) (normed s) ≤ _)
  vgrow [hb, he, h.base]

omit hn hu hv in
lemma outer (hl : v-u ≲ 1) :
    Ev (Through (gi a.d.g) Player.arena u e v ∧
      dist (pRay (gi a.G) u e v) (pRay (gi a.d.g) u e v) ≤ a.s.b ^ 90000) := by
  have ho' : Ev (a.player.Outside a.s (gi a.G) u (normed e) v) := by
    filter_upwards [ho] with j ho w hw i hi
    have he := congrArg Prod.fst (pRay_normed (gi a.G) u e w)
    simp only [pRay, normed_fst] at he
    rw [he]
    exact ho w hw i hi
  simpa only [pRay_normed, through_normed] using h.outer_unit
    (ht.mono fun ht => rad_normed ht.lives.start.2) (ht.mono fun ht => through_normed.mpr ht) ho' hl

end Test

/-! ## Interior margin, linearized phase matching, and delay -/

def Env.tangent (a : Env) (t : Tick) (v : Phase) : Hb.Ends :=
  (((a.p.U t .future ⬝ᵥ v.1) / a.s.L, a.p.T t v.1), a.p.T t.succ (a.rayD t v).1)

namespace Stage

variable {a : Env} (h : Stage a) {t : Tick} (ht : a.s.Leg t) {u : ℝ}
include h ht

lemma duration_pos : 0 < a.p.duration t := sub_pos.mpr (h.drum.lt ht)

lemma mid_center : a.p.Mid a.s t (a.p.middle t) := by
  rw [Drum.Mid, Drum.middle, sub_self, abs_zero]
  exact mul_nonneg h.good.a_pos.le (h.duration_pos ht).le

lemma mid_margin (hm : a.p.Mid a.s t u) :
    a.p.duration t / 3 ≤ u - a.p.stamp t ∧
      a.p.duration t / 3 ≤ a.p.stamp t.succ - u := by
  have he := mul_le_mul_of_nonneg_right h.early (h.duration_pos ht).le
  unfold Drum.Mid at hm
  rw [abs_le] at hm
  unfold Drum.duration at *
  constructor <;> linarith only [hm, he, h.drum.lt ht]

lemma mid_span (hm : a.p.Mid a.s t u) : u ∈ a.p.span t := by
  have hp : 0 < a.p.duration t / 3 := div_pos (h.duration_pos ht) (by norm_num)
  exact ⟨sub_nonneg.mp (hp.le.trans (h.mid_margin ht hm).1),
    sub_nonneg.mp (hp.le.trans (h.mid_margin ht hm).2)⟩

variable [ChangeAPI]

lemma phase_tangent (v : Phase) :
    (a.leg t).tangent (met a.d.g) ((a.clock t).res (a.p.stamp t) v) = a.tangent t v := by
  have hj : (phaseD (ray (met a.d.g)) (a.leg t).s (a.leg t).e (a.leg t).t
      ((a.clock t).res (a.p.stamp t) v)).1 = a.scale t .past • (a.rayD t v).1 :=
    congrArg Prod.fst ((h.clock_model t).rayD ((h.wick.through ht).mono pit_arena) v)
  rw [Leg.tangent, hj]
  exact Prod.ext (a.linear ..) (a.linear_T ..)

lemma offset :
    (a.leg t).offset (met a.d.g) a.s.r = a.m.mismatch a.p a.s (gi a.d.g) t := by
  have he : (a.leg t).e.1 = a.scale t .future • (a.m.src t).1 := rfl
  have hv : ((a.leg t).model (met a.d.g) (a.leg t).t).1 =
      a.scale t .past • (a.m.dst a.p (gi a.d.g) t).1 := congrArg Prod.fst (h.leg_final ht)
  rw [Leg.offset, he, hv]
  dsimp only [Env.leg]
  rw [a.tip_sp, a.tip_sp, ← smul_sub, ← smul_sub, a.linear_fst, a.linear_fst]
  simp only [Tick.tip, Wick.mismatch]
  ring

lemma delay_of (hs : a.solution (a.leg t) (a.player.E t)) :
    |a.player.E t 0 - a.shim t / a.s.b ^ 5| ≤ 1 / a.s.b ^ 3 := by
  obtain ⟨_, _, hs⟩ := hs
  have hd := hs.delay
  rw [h.offset ht] at hd
  have hl : 1 / a.s.b ^ 2 + 1 / a.s.b ^ 2 ≤ 1 / a.s.b ^ 3 := by
    have hp := h.good.b_pos
    field_simp
    linarith only [h.small]
  exact (abs_sub_le _ _ _).trans ((add_le_add hd (h.delay _ ht)).trans hl)

end Stage

namespace Test

variable {a : Hy Env} {M : ℝ} (h : Test a M) {t : Hy Tick}
  (ht : Ev (a.s.Leg t)) {u : Hy ℝ}
include h ht

lemma mid_span (hm : Ev (a.p.Mid a.s t u)) : Ev (u ∈ a.p.span t) := by
  filter_upwards [hm, h.stage, ht] with i hm ha ht using ha.mid_span ht hm

lemma middle (hm : Ev (a.p.Mid a.s t u)) :
    Ev ((a.clock t).now u ∈ (a.leg t).middle a.B) := by
  have hmarg : Ev (a.p.duration t / 3 ≤ u - a.p.stamp t ∧
      a.p.duration t / 3 ≤ a.p.stamp t.succ - u) := by
    filter_upwards [hm, h.stage, ht] with i hm ha ht using ha.mid_margin ht hm
  have hs := h.mid_span ht hm
  have hu := h.mild ht hs
  have hz : Ev ((a.leg t).s ≤ (a.clock t).now u ∧ (a.clock t).now u ≤ (a.leg t).t) :=
    hs.mono fun hh => Stage.span_now hh
  have hs : (a.clock t).now u - (a.leg t).s ≐[Λ] u - a.p.stamp t :=
    (h.mild_start t).span hu
  have he : (a.leg t).t - (a.clock t).now u ≐[Λ] a.p.stamp t.succ - u :=
    hu.span (h.mild_end ht)
  have hm' : Ev (
      ((a.leg t).t - (a.leg t).s) / a.B ≤ (a.clock t).now u - (a.leg t).s ∧
      ((a.leg t).t - (a.leg t).s) / a.B ≤ (a.leg t).t - (a.clock t).now u) := by
    ugrow [hs, he, hz, hmarg, h.duration_pos ht, h.duration ht, h.huge]
  exact hm'.mono fun hh => ⟨le_sub_iff_add_le'.mp hh.1, le_sub_comm.mp hh.2⟩

end Test

/-! ## Transfer of solutions -/

def Env.Open (a : Env) (q : Hb.Ends) : Prop := ‖q‖ < 1 / a.s.b ^ 100000000

def Env.state (a : Env) (t : Tick) (u : ℝ) := a.player.state (gi a.G) t u

def Env.wick (a : Env) (t : Tick) := a.m.proj a.p (gi a.d.g) t

def Env.raw (a : Env) (t : Tick) (u : ℝ) :=
  (a.leg t).state (met a.G) (a.player.E t) ((a.clock t).now u)

def Env.lift (a : Env) (t : Tick) (d : Hb.Phase) :=
  (a.cut t .future).ofChart d

def Env.toss (a : Env) (t : Tick) (q : Hb.Ends) :=
  Hb.launch (a.player.E t) q

abbrev Env.Goes (a : Env) (t : Tick) (e : Phase) :=
  Through (gi a.G) Player.inner (a.p.stamp t) e (a.p.stamp t.succ)

structure Start (a : Env) (t : Tick) (q : Hb.Ends) : Prop extends Stage a where
  ht : a.s.Leg t
  row : (a.cut t .future).Global
  col : (a.cut t .past).Global
  sol : (a.leg t).SolAt 6 a.B a.s.b a.s.r (met a.d.g) (met a.G) (a.player.E t) q

lemma Start.launch_up {a : Env} {t} {q} (h : Start a t q) (d : Hb.Phase) :
    (a.leg t).row.cut.ofChart d =
      (a.clock t).res (a.p.stamp t) (a.lift t d) :=
  (a.clock t).grow_ofChart _ h.row d

structure Active (a : Env) (t : Tick) (q : Hb.Ends) : Prop extends Start a t q where
  through : a.Goes t (a.player.start t q)

namespace Active

variable {a : Env} {t : Tick} {q : Hb.Ends} (h : Active a t q)
include h

lemma nearby : ∀ᶠ d in 𝓝 (a.toss t q), a.Goes t (a.lift t d) := by
  have hl : ContinuousAt (a.lift t) (a.toss t q) :=
    (h.row.there _).cd_ofChart.continuousAt
  exact (tendsto_const_nhds.prodMk_nhds (hl.tendsto.prodMk_nhds tendsto_const_nhds)).eventually
    (h.through.eventually inner_open)

lemma cd_start : ContDiffAt ℝ 1 (a.player.start t) q :=
  (h.row.there _).cd_ofChart.comp q h.sol.data.cd_launch

lemma sub {u : ℝ} (hu : u ∈ a.p.span t) :
    Through (gi a.G) Player.inner (a.p.stamp t) (a.player.start t q) u :=
  h.through.sub (h.span h.ht ▸ hu)

variable [ChangeAPI]

lemma flight :
    Cut.flight (met a.G) (a.leg t).s (a.leg t).t (a.leg t).row.cut (a.leg t).col.cut
       =ᶠ[𝓝 (a.toss t q)] a.player.flight (gi a.G) t := by
  filter_upwards [h.nearby] with d hd
  rw [Cut.flight, h.launch_up, a.s_leg, a.t_leg,
    (h.clock_actual t).ray_eq (hd.mono inner_arena)]
  exact (a.clock t).grow_chart _ h.col _

lemma leg : Hb.LegAt (a.player.flight (gi a.G) t) (a.player.E t) q := by
  refine ⟨h.sol.data.cd, h.sol.data.cd_launch,
    h.sol.data.cd_map.congr_of_eventuallyEq h.flight.symm, h.sol.data.pos, ?_⟩
  exact (h.flight.symm.comp_tendsto h.sol.data.cd_launch.continuousAt).trans h.sol.data.germ

lemma flies : Cut.Flies (gi a.G) (a.p.stamp t) (a.p.stamp t.succ)
    (a.cut t .future) (a.cut t .past) (a.toss t q) := by
  refine ⟨h.row.there _, h.through.lives, h.col.here _, ?_⟩
  have hp := h.sol.flies.finish.pos
  have he : a.lift t (Hb.launch (a.player.E t) q) = a.player.start t q := rfl
  rw [h.launch_up, he, a.s_leg, a.t_leg,
    (h.clock_actual t).ray_eq (h.through.mono inner_arena)] at hp
  rw [← (a.clock t).grow_omega (a.p.stamp t.succ) h.col]
  exact hp

variable {u : ℝ}

lemma state_germ (hu : u ∈ a.p.span t) :
    a.raw t u =ᶠ[𝓝 q] ((a.clock t).proj u) ∘ a.state t u := by
  filter_upwards [h.sol.data.cd_launch.continuousAt.eventually h.nearby] with y hy
  have he : a.lift t (Hb.launch (a.player.E t) y) = a.player.start t y := rfl
  rw [he] at hy
  rw [Env.raw, Leg.state, h.launch_up, he, a.s_leg]
  exact (h.clock_actual t).proj_eq ((hy.sub (h.span h.ht ▸ hu)).mono inner_arena)

lemma state (hu : u ∈ a.p.span t) :
    a.raw t u q = (a.clock t).proj u (a.state t u q) := (h.state_germ hu).self_of_nhds

omit [ChangeAPI] in
lemma cd_state (hu : u ∈ a.p.span t) : ContDiffAt ℝ 1 (a.state t u) q :=
  (cd_phase (h.sub hu).lives.p_cd1).comp q h.cd_start

lemma stateD (hu : u ∈ a.p.span t) (w : Hb.Ends) :
    a.s.r⁻¹ • fderiv ℝ (a.raw t u) q w =
      (a.clock t).proj u (a.s.r⁻¹ • fderiv ℝ (a.state t u) q w) := by
  rw [(h.state_germ hu).fderiv_eq,
    fderiv_comp _ (ContinuousLinearMap.differentiableAt _)
      ((h.cd_state hu).differentiableAt (by decide)),
    ContinuousLinearMap.fderiv, map_smul]
  rfl

end Active

namespace Test

variable [ChangeAPI] {a : Hy Env} {M : ℝ} (h : Test a M)
  {t : Hy Tick} (ht : Ev (a.s.Leg t)) {q : Hy Hb.Ends} (hq : Ev (a.Open q))
include h ht hq

lemma start : Ev (Start a t q) := by
  filter_upwards [h.stage, ht, h.global_ok ht Half.future, h.global_ok ht Half.past, hq, h.sol ht]
    with i ha ht hr hc hq hs
  obtain ⟨J, hJ, hs⟩ := hs
  have ho := hs.point q hq
  have hj : 6 ≤ J := (by decide : 6 ≤ 8).trans hJ
  exact ⟨ha, ht, hr.cut, hc.cut, { ho with
    cd := ho.cd.of_le (by exact_mod_cast hj)
    jet := (jnorm_mono hj).trans ho.jet }⟩

lemma raw_inner :
    Ev (∀ u ∈ a.p.span t, rad (((a.clock t).c u)⁻¹ • (a.raw t u q).1) < 0.114) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  have hx : Ev (rad (a.m.state a.p (gi a.d.g) t u).1 ≤ 0.113) := by
    filter_upwards [h.stage, ht, hu] with i ha ht hu using ha.span_pit ht hu
  refine (h.mild ht hu).return_ball (by norm_num) hx ?_
  have he : Ev (dist (a.raw t u q).1 ((a.clock t).c u • (a.m.state a.p (gi a.d.g) t u).1) ≤
      a.s.b ^ 1000000) := by
    filter_upwards [h.start ht hq, hu] with i hs hu
    have hp := hs.sol.pos _ (Stage.span_now hu)
    rw [hs.leg_model hs.ht hu] at hp
    exact hp
  vgrow [he, h.tune.bend]

lemma active : Ev (Active a t q) := by
  filter_upwards [h.start ht hq, h.raw_inner ht hq] with i hs hi
  have he : (a.leg t).row.cut.ofChart (Hb.launch (a.player.E t) q) =
      (a.clock t).res (a.p.stamp t) (a.player.start t q) := hs.launch_up _
  have hp (u) : (a.raw t u q).1 = (ray (met a.G) ((a.clock t).now (a.p.stamp t))
      ((a.clock t).res (a.p.stamp t) (a.player.start t q)) ((a.clock t).now u)).1 := by
    rw [Env.raw, Leg.state, he]
    rfl
  have ha : Through (gi a.G) Player.arena (a.p.stamp t) (a.player.start t q)
      (a.p.stamp t.succ) := by
    have hl := hs.sol.through
    rw [he] at hl
    refine (hs.clock_actual t).through.mp ⟨hl.lives, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := (a.clock t).covers hu
    rw [← hs.span hs.ht] at hv
    have hw := (a.clock t).event_mem v ((hi v hv).trans (by norm_num))
    rw [Dial.event, smul_inv_smul₀ ((a.clock t).pos _).ne', hp] at hw
    exact hw
  refine ⟨hs, ha.lives, fun u hu => ?_⟩
  have hw := hi u ((hs.span hs.ht).symm ▸ hu)
  rw [hp, (hs.clock_actual t).ray_eq (ha.sub hu), Dial.res_apply,
    inv_smul_smul₀ ((a.clock t).pos _).ne'] at hw
  simpa [Player.inner] using hw

lemma jet :
    Ev (jnorm 6 (fun w => a.player.E t w - a.player.E t 0 - a.p.gain t * w.1.1) q ≤
      a.s.b ^ 900000) := by
  have hle : Ev (a.s.b ^ 1000000 ≤ a.s.b ^ 900000) := by ugrow [h.base, h.tune.bend]
  filter_upwards [h.start ht hq, hle] with i hs hl using hs.sol.jet.trans hl

lemma near_pos {u : Hy ℝ} (hu : Ev (u ∈ a.p.span t)) :
    Ev (dist (a.state t u q).1 (a.wick t u).1 ≤ a.s.b ^ 900000) := by
  have he : Ev (dist ((a.clock t).c u • (a.state t u q).1)
      ((a.clock t).c u • (a.wick t u).1) ≤ a.s.b ^ 1000000) := by
    filter_upwards [h.active ht hq, hu] with i ha hu
    have hp : dist (a.raw t u q).1 _ ≤ _ := ha.sol.pos _ (Stage.span_now hu)
    rw [ha.state hu, ha.leg_model ha.ht hu] at hp
    exact hp
  vgrow [he, (h.mild ht hu).scale_dist (a.state t u q).1 (a.wick t u).1, h.base, h.tune.bend]

lemma near_state {u : Hy ℝ} (hu : Ev (u ∈ a.p.span t)) :
    Ev (dist (a.state t u q) (a.wick t u) ≤ a.s.b ^ (0.09:ℝ)) := by
  have he : Ev (dist ((a.clock t).proj u (a.state t u q))
      ((a.clock t).proj u (a.wick t u)) ≤ a.s.b ^ (0.1:ℝ)) := by
    filter_upwards [h.active ht hq, hu] with i ha hu
    have hp : dist (a.raw t u q) _ ≤ _ := ha.sol.near _ (Stage.span_now hu)
    rw [ha.state hu, ha.leg_proj ha.ht hu] at hp
    exact hp
  vgrow [he, (h.mild ht hu).proj_dist (a.state t u q) (a.wick t u), h.base, h.tune.bend]

lemma sharp {u : Hy ℝ} (hx : Ev (a.p.Mid a.s t u ∨
    (∃ k, u = a.p.stamp (t.tip k) ∧ ¬ a.s.Corner (t.tip k)))) :
    Ev (dist (a.state t u q) (a.wick t u) ≤ a.s.b ^ 900000) := by
  have hu : Ev (u ∈ a.p.span t) := by
    filter_upwards [h.stage, ht, hx] with i ha ht hx
    rcases hx with hm|⟨k, he, _⟩
    · exact ha.mid_span ht hm
    rw [he]
    exact ha.span_time ht k
  have hm : Ev (a.p.Mid a.s t u → (a.clock t).now u ∈ (a.leg t).middle a.B) :=
    ev_imp.mpr (fun hx => h.middle ht hx)
  have he : Ev (dist ((a.clock t).proj u (a.state t u q))
      ((a.clock t).proj u (a.wick t u)) ≤ a.s.b ^ 1000000) := by
    filter_upwards [h.active ht hq, hu, hm, hx] with i ha hu hm hx
    rw [← ha.state hu, Env.wick, ← ha.leg_proj ha.ht hu]
    apply ha.sol.close
    rcases hx with hm'|⟨k, he, hn⟩
    · exact .inl (hm hm')
    rw [he]
    cases k
    · exact .inr (.inr ⟨rfl, (a.gate t .past).mpr hn⟩)
    · exact .inr (.inl ⟨rfl, (a.gate t .future).mpr hn⟩)
  vgrow [he, (h.mild ht hu).proj_dist (a.state t u q) (a.wick t u), h.base, h.tune.bend]

lemma unique {e : Hy Phase} (hg : Ev (a.Goes t e))
    (h₁ : Ev ((a.cut t .future).coord e.1 = q.1))
    (h₂ : Ev (((a.cut t .past).coord
        (ray (gi a.G) (a.p.stamp t) e (a.p.stamp t.succ)).1).2 = q.2))
    (hd : Ev (dist (pRay (gi a.G) (a.p.stamp t) e (a.p.middle t))
        (a.wick t (a.p.middle t)) ≤ a.s.b ^ 20000)) :
    Ev (normed e = normed (a.player.start t q)) := by
  let u : Hy ℝ := a.p.middle t
  have hm : Ev (a.p.Mid a.s t u) := by
    filter_upwards [h.stage, ht] with i ha ht using ha.mid_center ht
  have hu := h.mid_span ht hm
  have he : Ev (dist ((a.clock t).proj u (pRay (gi a.G) (a.p.stamp t) e u))
      ((a.clock t).proj u (a.wick t u)) ≤ a.s.b ^ 10000) := by
    vgrow [hd, (h.mild ht hu).proj_dist (pRay (gi a.G) (a.p.stamp t) e u) (a.wick t u),
      h.base, h.tune.bend]
  filter_upwards [h.start ht hq, h.middle ht hm, hg, h₁, h₂, hu, he] with i ha hm hg h₁ h₂ hu he
  have hs := ha.clock_actual t
  have hw := hg.mono inner_arena
  apply (a.clock t).proj_inj (a.p.stamp t)
  rw [← Dial.normed_res, ← Dial.normed_res]
  have heq : (a.leg t).row.cut.ofChart (Hb.launch (a.player.E t) q) =
      (a.clock t).res (a.p.stamp t) (a.player.start t q) := ha.launch_up _
  rw [← heq]
  refine ha.sol.unique _ (hs.through.mpr hw).lives ?_ ?_ _ hm ?_
  · exact ((a.clock t).grow_coord _ _ e.1).trans h₁
  · rw [a.s_leg, a.t_leg, hs.ray_eq hw]
    exact (congrArg Prod.snd ((a.clock t).grow_coord _ _ _)).trans h₂
  · rw [ha.leg_proj ha.ht hu, a.s_leg, hs.proj_eq (hw.sub (ha.span ha.ht ▸ hu))]
    exact he

lemma near :
    Ev (a.player.Near a.m a.s (gi a.d.g) (gi a.G) t q) := by
  have hp : Ev (∀ u ∈ a.p.span t, dist (a.state t u q).1 (a.wick t u).1 ≤ a.s.b ^ 900000) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hu => h.near_pos ht hq hu
  have hs : Ev (∀ u ∈ a.p.span t, dist (a.state t u q) (a.wick t u) ≤ a.s.b ^ (0.09:ℝ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hu => h.near_state ht hq hu
  have hh : Ev (∀ u, a.p.Mid a.s t u ∨
      (∃ k, u = a.p.stamp (t.tip k) ∧ ¬ a.s.Corner (t.tip k)) →
      dist (a.state t u q) (a.wick t u) ≤ a.s.b ^ 900000) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hu => h.sharp ht hq hu
  have hu : Ev (∀ e, a.Goes t e → (a.cut t .future).coord e.1 = q.1 →
      ((a.cut t .past).coord (ray (gi a.G) (a.p.stamp t) e (a.p.stamp t.succ)).1).2 = q.2 →
      dist (pRay (gi a.G) (a.p.stamp t) e (a.p.middle t)) (a.wick t (a.p.middle t))
        ≤ a.s.b ^ 20000 → normed e = normed (a.player.start t q)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hg => ev_imp.mpr fun h₁ => ev_imp.mpr fun h₂ =>
      ev_imp.mpr (h.unique ht hq hg h₁ h₂)
  filter_upwards [hp, hs, hh, hu] with i hp hs hh hu
    using ⟨hp _, hs _, hh _, hu _⟩

end Test

def Env.kick (a : Env) (t : Tick) (q : Hb.Ends) (u : ℝ) (w : Hb.Ends) : Phase :=
  a.s.r⁻¹ • fderiv ℝ (a.state t u) q w

def Env.target (a : Env) (t : Tick) (u : ℝ) (v : Phase) : Phase :=
  phaseD (pRay (gi a.d.g)) (a.p.stamp t) (a.m.src t) u v

/-- Mid-leg Jacobi comparison. Matching tangent data in physical
coordinates is equivalent to matching in chamber coordinates. Here
we take bounded endpoint variations; for the angular part we impose
exact zero spatial derivative and measure angle derivative multiplied by
duration. -/
lemma Test.diff [ChangeAPI] {a : Hy Env} {M : ℝ} (h : Test a M)
    {t : Hy Tick} (ht : Ev (a.s.Leg t)) {q : Hy Hb.Ends} (hq : Ev (a.Open q))
    {u : Hy ℝ} (hm : Ev (a.p.Mid a.s t u)) {w : Hy Hb.Ends} (hw : ‖w‖ ≲ 1)
    {v : Hy Phase} (he : Ev (a.tangent t v = w)) :
    let k : Hy Phase := a.kick t q u w
    let f : Hy Phase := a.target t u v
    dist k.1 f.1 ≺ 1 ∧ (Ev (k.1 = 0) → dist (a.p.duration t • k.2)
      (a.p.duration t • f.2) ≺ 1) := by
  intro k f
  have hu := h.mid_span ht hm
  have hphys : Ev (
      dist ((a.clock t).c u • k.1) ((a.clock t).c u • f.1) ≤ a.s.b ^ (0.1:ℝ) * ‖w‖ ∧
      (k.1 = 0 → ((a.leg t).t - (a.leg t).s) * dist k.2 f.2 ≤ a.s.b ^ (0.1:ℝ) * ‖w‖)) := by
    filter_upwards [h.active ht hq, hu, h.middle ht hm, he] with i ha hu hm he
    have hh := ha.sol.diff _ (Stage.span_now hu) ((a.clock t).res (a.p.stamp t) v)
    have hi : phaseD (pRay (met a.d.g)) (a.leg t).s (a.leg t).e ((a.clock t).now u)
        ((a.clock t).res (a.p.stamp t) v) = (a.clock t).proj u f :=
      (ha.clock_model t).projD (ha.span_through ha.ht hu) v
    have hz : a.s.r⁻¹ • fderiv ℝ ((a.leg t).state (met a.G) (a.player.E t)
        ((a.clock t).now u)) q w = (a.clock t).proj u k := ha.stateD hu w
    dsimp only at hh
    rw [ha.phase_tangent ha.ht, he, hi, hz, Dial.proj_apply, Dial.proj_apply] at hh
    exact ⟨hh.1, fun hk => hh.2 hm (by simp [hk])⟩
  obtain ⟨hx, hy⟩ := ev_and.mp hphys
  constructor
  · vgrow [hx, hw, (h.mild ht hu).scale_dist k.1 f.1, h.tune.bend, h.base]
  intro hk
  simp only [dist_eq_norm, ← smul_sub]
  vgrow [ev_imp.mp hy hk, hw, h.duration ht, h.length_pos ht, h.tune.bend, h.base]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play
