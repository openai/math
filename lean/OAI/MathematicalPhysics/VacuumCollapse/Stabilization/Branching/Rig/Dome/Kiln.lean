module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Cell
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Tune
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Interface for delay potentials

The smoothed potentials of Mm1–Mm2 and some common estimates also
used in modifying the pulses and estimating interaction errors.

We use a tensor-valued potential. The primitive along the central
ray integrates a scalar multiple of the external metric perturbation
in the ray's frame. This primitive gets smoothed; then both the
effective metric perturbation used in the modification, and the
scalar delay, come from one potential, giving exact eikonal matching.
For now specify which properties we want to achieve; this will both
motivate the construction and allow verification a posteriori.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.EAlg Filter
open SmoothBranching.Cyl hiding back
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology ContDiff

sb_fix_matrix

local macro:max "H" : term => `(Ten ℝ)
local macro:max "X" : term => `(V 4)

/-- Given macro, one tensor potential on each synthetic half chart. -/
abbrev Kiln := Fabric → Lift → Half → Fabric

variable [Zoom] [Depth] [Bench]

/-- M in Mm2. Weights attach to a site view at a physical point. -/
def cost : Hy (Kit → Lift → X → ℝ) :=
  fun d i x => glint d i x ^ 2 + crossing d i x

/-- Narrower cone for cutoff. -/
def Gate : Hy (Half → X → Prop) :=
  fun h z => soft r (s h z) ≤ b * ρ z

/-- The scalar converting the metric perturbation to source of the
ray primitive (derivative in future synthetic ray direction
`tx 1 (sky ...)`, both halves). -/
def temper : Hy (Kit → Lift → Half → X → ℝ) :=
  fun d i h x => -(pace d i h x * pitch d i h x) / 2

/-- The external perturbation divided by r, before or after modification. -/
def stream : Hy (Fans H → Fabric → Lift → Fabric) :=
  fun f v i => r⁻¹ • (v + (chorus f - f i))

def source : Hy (Kit → Lift → Half → Fabric → Fabric) :=
  fun d i h e x => temper d i h x • (readout d i x *ᵥ e x)

/-- Physical point at label 0. -/
def center : Hy (Kit → Lift → Half → X → X) :=
  fun d i h x => (chart d i).ψ (setS h (back d i x) 0)

/-- Pointwise kiln estimates, obtained in synthetic coordinates. -/
structure Fired (d : Hy Kit) (i : Hy Lift) (h : Hy Half) (x : Hy X)
    (p e : Hy (Nil H)) : Prop where
  base : Joint subp 1 (thin d i x) p (back d i x)
  size : Joint poly (age d i x) (thin d i x) p (back d i x)
  grad : Joint poly (glint d i x) (thin d i x)
    (fun t => fderiv ℝ (p t)) (back d i x)
  hess : Joint poly (cost d i x / age d i x) (thin d i x)
    (fun t => fderiv ℝ (fderiv ℝ (p t))) (back d i x)

  radial : aspect d i x * glint d i x ≺[poly] 1 →
    Joint poly (aspect d i x * cost d i x) (thin d i x)
      (fun t z => fderiv ℝ (p t) z (tx 1 (sky d i h x)) -
        source d i h (e t) (center d i h x)) (back d i x)

structure Oven (d : Hy Kit) (s : Hy Suite) (K : Hy Kiln) : Prop where
  gate : Ev (∀ v i h z, ¬Gate h z → K v i h z = 0)
  echo : Ev (∀ v i h, d.has i → K v (bump i) h = K (recenter period v) i h)
  fired {v : Hy (Nil H)} (hv : Canvas v) {i : Hy Lift} {h : Hy Half} {x : Hy X}
    (hx : Ev (View d i x)) (hc : Ev (Cone d i h x)) :
    Fired d i h x (fun t => K (v t) i h) (fun t => stream s.h (v t) i)

structure Forge (a : Hy Lot) (s : Hy Songs) (K : Hy (Param → Kiln)) : Prop where
  oven {q : Hy Param} (hq : Ev (q ∈ a.K)) : Oven (a.d q) (s.row q) (K q)
  arrives {v : Hy (Param → Fabric)} (hv : Scroll a v) {q : Hy Param} (hq : Ev (q ∈ a.K))
    {i : Hy Lift} {h : Hy Half} {x : Hy X} (hx : Ev (View (a.d q) i x))
    (hc : Ev (Cone (a.d q) i h x)) :
    Arrives a.K (fun t => K t (v t) i h) q (back (a.d q) i x)

omit [Zoom] [Depth] [Bench] in
class KilnAPI : Prop where
  forge [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] (hw : weak = false)
      {a : Hy Lot} {s : Hy Songs} (ha : Tour a s) :
    ∃ K : Hy (Param → Kiln), Forge a s K

/-! ## Tools for strong array estimates -/

/-- Aperture used with the glint weight. -/
def nibWidth : Hy (Kit → Lift → X → ℝ) :=
  fun d i x => √(aspect d i x) + (glint d i x)⁻¹

/-- The part constant in the label; remaining piece is `jump`. -/
def cinder (h : Half) (f : Fabric) : Fabric :=
  fun z => f (setS h z 0)

variable {d : Hy Kit} {k : Hy Keys} {s : Hy Suite}
  {i j : Hy Lift} {h : Hy Half} {x : Hy X}

lemma tests (hd : Spot d) (hw : weak = false) :
    Ev (d.StrongTests S budget b r cabin) := by
  obtain ⟨_, _, h⟩ := hd.strong hw
  exact h.mono fun h => h.2.tests

lemma hit_of_adj (hd : Spot d) (h : Ev (Adj d i j)) :
    Ev (Hit d i j (aim d i j)) := by
  apply aim_hit
  filter_upwards [h, tests hd h.exists.choose_spec.1] with _ h ht using ht.aim _ _ h.2

variable [Early] [Slow] [Brief]

namespace Sight

variable (p : Sight d i x)
include p

lemma nib_tick :
    Ev (0 < nibWidth d i x) ∧
    nibWidth d i x ≐ √(aspect d i x) + (glint d i x)⁻¹ := by
  unfold nibWidth
  ugrow [p.ratio, p.glint_tick]

lemma width : Width subp r (nibWidth d i x) (back d i x) :=
  ⟨p.nib_tick.1, by ugrow [p.nib_tick, p.ratio, p.glint_tick],
    by ugrow [p.nib_tick, p.ratio, p.glint_tick, p.ticks]⟩

lemma axial (hd : Spot d) (hc : Ev (Cone d i h x)) :
    Opens subp h r (back d i x) (nibWidth d i x) ∨
      Ev (h = d.quiet i.1 ∧ rad (sky d i h x - axis) ≤ 0.0015) := by
  refine Or.imp_left (fun g : ‖sky d i h x - axis‖ ≲[subp] nibWidth d i x =>
    ⟨p.width.pos, p.width.upper, by ugrow [p.nib_tick, p.ratio, p.glint_tick, p.ticks], g⟩) ?_
  by_cases hz : glint d i x ≲[subp] 1
  · left; ugrow [(Opens.one subp r_pos hc).axial, hz, p.nib_tick, p.glint_tick, p.ratio]
  rcases p.glint_env.selection with g | ⟨j, hj, g⟩
  · exfalso; ugrow [hz, g, p.glint_tick]
  have e : Ev (h = (aim d i j).half) := (hc.and hj).mono fun t => t.1.unique t.2.2
  have ht := hit_of_adj hd (hj.mono And.left)
  by_cases hq : Ev (h = d.quiet i.1)
  · right
    have z : Ev (angle d i j x ≤ 0.0005) := by
      ugrow [g, hz, p.ratio, angle_nonneg d i j x, p.glint_tick]
    filter_upwards [ht, hq, e, z] with _ ht hq e z
    refine ⟨hq, ?_⟩
    rw [e]
    let a := aim d i j
    have hz : rad (a.sky - axis) ≤ 0.001 := ht.2.2.2.1
    change rad (sky d i a.half x - a.sky) ≤ _ at z
    rw [← sub_add_sub_cancel (sky d i a.half x) a.sky axis]
    exact (rad_add_le ..).trans ((add_le_add z hz).trans (by norm_num))
  · left
    have z : Ev (‖sky d i h x - axis‖ ≤ angle d i j x) := by
      filter_upwards [ht, ev_not.mpr hq, e] with _ ht hq e
      rw [← ht.2.2.2.2.1 (e ▸ hq), e]; exact norm_le_rad _
    ugrow [g, z, p.nib_tick, p.glint_tick, p.ratio]

end Sight

namespace Choir

variable (c : Choir d k s) (hw : weak = false)
include c hw

omit [Slow] [Brief] in
lemma vertical_bound (p : Sight d i x) (hc : Ev (Cone d i h x)) (t : Hy ℝ)
    (ht : Ev (|t| ≤ |label d i h x|)) :
    amp d i.1 * ε (setS h (back d i x) t) ≲[subp] volume d i x := by
  ugrow [c.volume_bound hw p, ε_vertical hc (set_inner hc ht)]

lemma jumping (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    ThinAt subp r (nibWidth d i x) (volume d i x * nibWidth d i x ^ 2)
      (jump h (original d s i)) (back d i x) := by
  have v := vertical_cost (by ugrow [p.ticks]) hc
  rcases p.axial c.hd hc with a | a
  · exact ax_jump r_pos a hc v fun t ht =>
      ((c.singer.tone p.has (Ω_vertical p.mem hc ht)).full_ax hw).mono (c.vertical_bound hw p hc t ht)
  · refine ((reg_jump (A := volume d i x) r_pos hc v ?_).narrow r_pos p.width.upper).mono
      (by ugrow [p.nib_tick, p.glint_tick, p.ratio, p.ticks])
    intro t ht
    refine ((c.singer.tone p.has (Ω_vertical p.mem hc ht)).full_quiet hw ?_).mono
      (c.vertical_bound hw p hc t ht)
    filter_upwards [a, set_inner hc ht] with _ a he
    rw [← a.1, bearing_setS]; exact ⟨he, a.2⟩

omit [Slow] [Brief] in
lemma stable (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Solo subp (volume d i x) (age d i x) (cinder h (original d s i)) (back d i x) := by
  have ht : Ev (|(0 : ℝ)| ≤ |label d i h x|) := by ugrow []
  have j := (((c.singer.tone p.has (Ω_vertical p.mem hc ht)).full hw).mono
    (c.vertical_bound hw p hc 0 ht)).thin
  refine (Thin.plot (p := fun y => setS h (back d i x + age d i x • y) 0) j r_pos
    (.of_cone (set_inner hc ht) (.of_forall (by simp)) ?_ ?_))
  · simp only [sp_setS]
    pjet [reach r (back d i x), set_size r_pos hc (set_inner hc ht)]
  · simp only [s_setS]; exact .zero

lemma jump_jet (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Solo subp (volume d i x * nibWidth d i x ^ 2) (thin d i x)
      (jump h (original d s i)) (back d i x) :=
  (c.jumping hw p hc).small r_pos p.width

end Choir

variable {y z : Hy X}

lemma Sight.glint_slide (p : Sight d i x) (q : Sight d i y)
    (hx : Ev (Cone d i h x)) (hy : Ev (Cone d i h y)) :
    (glint d i y)⁻¹ ≲ (glint d i x)⁻¹ + ‖sky d i h y - sky d i h x‖ + aspect d i y := by
  rcases p.glint_env.selection with u | ⟨j, hj, u⟩
  · ugrow [p.glint_tick, q.glint_tick, q.ratio, u]
  have e : Ev (h = (aim d i j).half) := (hx.and hj).mono fun t => t.1.unique t.2.2
  have g := q.glint_cover (hj.mono And.left)
    ((e.and hy).mono fun t => by unfold AimCone; rw [← t.1]; exact t.2)
  have a : Ev (|angle d i j y - angle d i j x| ≤ rad (sky d i h y - sky d i h x)) := by
    filter_upwards [e] with _ e
    rw [e, angle, angle]
    refine (abs_rad_sub_rad_le ..).trans ?_
    rw [sub_sub_sub_cancel_right]
  ugrow [g, a, radius_tick (sky d i h y - sky d i h x), u, p.ratio, q.ratio,
    p.glint_tick, q.glint_tick, angle_nonneg d i j x, angle_nonneg d i j y]

omit [Bench] [Slow] [Brief] in
lemma gate_cone (hz : Ev (Gate h z)) :
    Ev (OnCone h r z) ∧ Pulse.d r z ≺[subp] R r z := by
  unfold Gate at hz
  have hc : Ev (OnCone h r z) := by
    unfold OnCone; ugrow [hz, soft_tick r (Pulse.s h z), b_tick, r_pos]
  refine ⟨hc, ?_⟩
  ugrow [hz, cone_sizes r_pos hc, cone_d_any r_pos h z, soft_tick r (Pulse.s h z), b_tick, r_pos]

omit [Bench] [Early] [Slow] [Brief] in
lemma gate_closed (h : Hy Half) : Ev (IsClosed {z | Gate h z}) := by
  refine .of_forall ?_
  intro
  unfold Gate soft Pulse.s ρ
  have : Continuous (fun x : X => rad (sp x)) := continuous_rad.comp (by unfold sp; fun_prop)
  apply isClosed_le <;> fun_prop

/-! ## Echo compatibility of the frame geometry

All-fields identities, to be applied even to non-smooth inputs.
-/

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]

private lemma dy_jac (m : ℤ) (f : X → X) (z : X) :
    jacmat (dy m ∘ f) z = (2 : ℝ) ^ m • jacmat f z := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [Matrix.smul_mulVec, jacmat_mulVec, jacmat_mulVec,
    show dy m ∘ f = (2 : ℝ) ^ m • f from rfl, fderiv_const_smul_field]
  rfl

end

/-- Internal table of identities, valid on site slots. -/
structure Repeat [UIdx] (d : Kit) (i : Lift) : Prop where
  ψ : (chart d (bump i)).ψ = dy period ∘ (chart d i).ψ
  M : (chart d (bump i)).M = (chart d i).M
  inv (x : X) : back d (bump i) (dy period x) = back d i x
  screen (t : ℝ) (x : X) : Screen t d (bump i) (dy period x) ↔ Screen t d i x

omit [Early] [Slow] [Brief] in
lemma Venue.repeat_site (hd : Venue d) (hi : Ev (d.has i)) : Ev (Repeat d i) := by
  have p := hd.prism hi
  filter_upwards [p.echo, back_bump p, screen_bump p] with _ he hb hs
  specialize he 1
  rw [one_mul] at he
  exact ⟨he.1, he.2.1, hb, hs⟩

namespace Repeat

omit [Early] [Slow] [Brief]
variable [UIdx] {d : Kit} {i : Lift} (p : Repeat d i)
include p

lemma mount_echo (x : X) : mount d (bump i) (dy period x) = mount d i x := by
  rw [mount, mount, p.M, p.inv]

lemma hinge_echo (x : X) : hinge d (bump i) (dy period x) = hinge d i x := by
  rw [hinge, hinge, p.mount_echo, p.inv, p.ψ, dy_jac, mul_smul_comm, rad_dy,
    mul_inv_rev, mul_smul, inv_smul_smul₀ (zpow_ne_zero _ two_ne_zero)]

lemma unhinge_echo (x : X) : unhinge d (bump i) (dy period x) = unhinge d i x := by
  have h : (2 : ℝ) ^ (period : ℤ) ≠ 0 := zpow_ne_zero _ two_ne_zero
  rw [unhinge, unhinge, p.mount_echo, p.inv, p.ψ, dy_jac, mat_inv_real_smul, smul_mul_assoc, rad_dy,
    mul_comm _ (rad x), mul_smul, smul_inv_smul₀ h]

lemma pitch_echo (h : Half) (x : X) :
    pitch d (bump i) h (dy period x) = pitch d i h x := by
  rw [pitch, pitch, sky, sky, p.unhinge_echo, p.inv]

lemma temper_echo (h : Half) (x : X) :
    temper d (bump i) h (dy period x) = temper d i h x := by
  rw [temper, temper, p.pitch_echo, pace, pace, sky, sky, p.hinge_echo, p.inv]

lemma source_echo (h : Half) (f : Fabric) (x : X) :
    source d (bump i) h f (dy period x) = source d i h (recenter period f) x := by
  rw [source, source, p.temper_echo, readout, readout, p.mount_echo]; rfl

end Repeat

omit [Early] [Slow] [Brief] in
lemma stream_echo [UIdx] {f : Fans H} (hf : OnBeat period f) (v : Fabric) (i : Lift) :
    recenter period (stream f v (bump i)) = stream f (recenter period v) i := by
  funext x
  change r⁻¹ • (_ + (chorus f (dy period x) - f (bump i) (dy period x))) = _
  rw [hf.chorus, hf]
  rfl

/-! ## Chart continuity -/

variable {a : Hy Lot} {songs : Hy Songs} {q : Hy Param}

/-- A site on the stage. -/
structure Listen (a : Hy Lot) (q : Hy Param) (i : Hy Lift) : Prop where
  stage : Stage a
  hq : Ev (q ∈ a.K)
  hi : Ev ((a.d q).has i)

namespace Listen

omit [Early] [Slow] [Brief]

variable (l : Listen a q i)
include l

lemma arr_ψ (hz : Ev (z ∈ Ω (a.d q) i)) :
    Arrives a.K (fun t => (chart (a.d t) i).ψ) q z := by
  intro n
  filter_upwards [l.stage.thread.ψ n, l.hq, l.hi, hz] with _ h hq hi hz using h _ hq _ hi _ hz

lemma arr_M (hz : Ev (z ∈ Ω (a.d q) i)) :
    Arrives a.K (fun t => (chart (a.d t) i).M) q z := by
  intro n
  filter_upwards [l.stage.thread.M n, l.hq, l.hi, hz] with _ h hq hi hz using h _ hq _ hi _ hz

variable (p : Sight (a.d q) i x)
include p

lemma inv : Arrives a.K (fun t => back (a.d t) i) q x :=
  l.stage.tracks_back l.hq p.screen

lemma mat : Arrives a.K (fun t => mount (a.d t) i) q x :=
  l.stage.tracks_mount l.hq p.screen

lemma read : Arrives a.K (fun t => readout (a.d t) i) q x :=
  (l.mat p).smooth action (.of_forall (smooth_action contDiffWithinAt_id))

lemma jac : Arrives a.K (fun t y => jacmat (chart (a.d t) i).ψ (back (a.d t) i y)) q x :=
  (l.inv p).andThen (.pi fun j => .pi fun k => ((l.arr_ψ p.mem).pd k).apply j)

lemma arr_unhinge : Arrives a.K (fun t => unhinge (a.d t) i) q x :=
  (arrives_rad p.ne).smul (((l.jac p).minv p.here.jdet).mm (l.mat p))

variable (hc : Ev (Cone (a.d q) i h x))
include hc

lemma dir : Arrives a.K (fun t => sky (a.d t) i h) q x :=
  (l.inv p).smooth _ (hc.mono fun h => smooth_bearing _ h.pos)

lemma arr_pitch : Arrives a.K (fun t => pitch (a.d t) i h) q x :=
  ((l.arr_unhinge p).transpose.mv
    ((l.dir p hc).smooth wick (.of_forall (wick_cd contDiffAt_id)))).apply 0

lemma arr_temper : Arrives a.K (fun t => temper (a.d t) i h) q x := by
  have hh : Arrives a.K (fun t => hinge (a.d t) i) q x :=
    ((arrives_rad p.ne).inv (p.rad_pos.mono fun h => h.ne')).smul
      (((l.mat p).minv p.here.mdet).mm (l.jac p))
  have hp : Arrives a.K (fun t => pace (a.d t) i h) q x :=
    (hh.mv ((l.dir p hc).smooth ray (.of_forall (ray_cd contDiffAt_id)))).apply 0
  unfold temper; simp only [div_eq_mul_inv]
  exact (hp.mul (l.arr_pitch p hc)).neg.mul (.constant _)

lemma arr_source {e : Hy (Param → Fabric)} (he : Arrives a.K e q x) :
    Arrives a.K (fun t => source (a.d t) i h (e t)) q x :=
  (l.arr_temper p hc).smul ((l.read p).mv he)

end Listen

namespace Tour

variable (m : Tour a songs) (hq : Ev (q ∈ a.K))
include m hq

lemma arr_chorus (hx : Ev (x ≠ 0)) :
    Arrives a.K (fun t => chorus (songs.row t).h) q x :=
  arrives_tracks (fun n => m.sweep.stage.chorus_tracks
    (fun _ hp => (m.choir hp).plays) (m.songs.tracks n)) hq hx

lemma arr_stream {v : Hy (Param → Fabric)} (hv : Scroll a v) (hx : Ev (x ≠ 0)) :
    Arrives a.K (fun t => stream (songs.row t).h (v t) i) q x :=
  .smul (.constant _) ((arrives_tracks hv.tracks hq hx).add
    ((m.arr_chorus hq hx).sub (m.arrives hq hx i)))

end Tour

/-! ## Rates and rooms at a site -/

namespace Sight

variable (p : Sight d i x)
include p

lemma solo_temper (hc : Ev (Cone d i h x)) :
    Solo subp 1 (age d i x * rad x) (temper d i h) x := by
  unfold temper
  pjet [p.solo_pitch hc, p.solo_pace hc]

lemma temper_unit (hd : Venue d) (hc : Ev (Cone d i h x)) :
    temper d i h x ≐[subp] 1 := by
  have hl := hd.lift_length p.has
  unfold temper; ugrow [p.pace_unit hl hc, p.pitch_unit hl hc]

lemma soft_label (hc : Ev (Cone d i h x)) :
    soft r (label d i h x) ≐ thin d i x :=
  by ugrow [cone_sizes r_pos hc, cone_d_any r_pos h (back d i x),
       soft_tick r (label d i h x), p.ticks]

lemma gated (hc : Ev (Cone d i h x)) (ha : aspect d i x ≺[poly] 1) :
    Ev (Gate h (back d i x)) := by
  unfold Gate
  ugrow [p.ratio, p.ticks, ha, p.soft_label hc, cone_sizes r_pos hc, b_tick]

lemma rates :
    Ev (0 < rad x ∧ 0 < r ∧ r ≤ thin d i x ∧ thin d i x ≤ age d i x ∧
      aspect d i x = thin d i x / age d i x ∧ 1 ≤ glint d i x) ∧
    age d i x ≲[subp] 1 ∧ glint d i x ≲ (aspect d i x)⁻¹ := by
  refine ⟨?_, p.ticks.2, p.glint_tick.2⟩
  ugrow [p.ratio, p.glint_tick, p.ticks]

lemma cost_rate (hd : Venue d) :
    Ev (1 ≤ crossing d i x ∧ cost d i x = glint d i x ^ 2 + crossing d i x) ∧
    crossing d i x ≲ (aspect d i x)⁻¹ :=
  ⟨(hd.crossing_tick p.screen).1.and (.of_forall rfl), (hd.crossing_tick p.screen).2⟩

lemma room (hi : Ev (View d i x)) (hz : ‖z - back d i x‖ ≺[mac] 1) :
    Ev (z ∈ Ω d i ∧ Window d i ((chart d i).ψ z) ∧
        back d i ((chart d i).ψ z) = z) ∧
    ‖(chart d i).ψ z - x‖ ≲[subp] rad x * ‖z - back d i x‖ := by
  have f {t : ℝ} (ht : 3 < t) : Ev (z ∈ (tube d i t).region) := by
    apply flat_margin (.of_forall ht) (.of_forall ((show (1 : ℝ) ≤ 3 by norm_num).trans ht.le))
      (hi.mono fun h => h.2.2.1)
    have e : Ev (0 < t - 3) := .of_forall (sub_pos.mpr ht)
    ugrow [hz, e]
  have hm : Ev (z ∈ Ω d i) := f (by norm_num)
  exact ⟨hm.and ((screen_ψ p.prism p.has (.of_forall (by norm_num))
    (f (by norm_num))).and (((back_chart p.prism).and hm).mono fun t => t.1 t.2)),
    p.ψ_lip (by norm_num) hi hz⟩

end Sight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
