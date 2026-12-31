module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Screening
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.ShutterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Album.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Solar.High
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# The remaining optical outputs

The air projection is retained through correction, while we also
acquire expanding-chamber data. On this arc we establish the regular
operation, vanishing detuning and output control for the marking
system on the air field, also using the optional pin reading in E. See Ho.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Ultra.Grow Ultra.UPar

open Filter Set Ultra
open Wedge Ray EAlg Port.Control Port.Control.Base
open Album.Base (zero beam venue)
open scoped Topology ContDiff FastInstances

open Booth (cmd)

section
variable [Base] [Keys] {e : Cal.Env} {r s : ℝ} {t : Tilt e} {u : Rush e}

lemma Projectible.pre (h : Projectible s u) (ht : t.Good r s) :
    Projectible r (preview t u) where
  sound hp := by
    unfold Disk at hp
    filter_upwards [h.sound (ht.lt _ hp), ht.jets, hp] with i hs hj hp x
    exact LocalJet.comp (u:=t.fn) (hs x) hj (by simpa)
  per hp := h.per (ht.lt _ hp)

lemma Projected.pre [Layout] {N b f} (h : Projected N s u b f) (ht : t.Good r s) :
    Projected N r (preview t u) (preview t b) (preview t f) := by
  refine ⟨h.toProjectible.pre ht, h.lab, h.mask, h.leader.pre ht, h.split.pre ht, ?_⟩
  filter_upwards [h.origin, ht.origin] with i h ht
  simpa [preview, ht]

end

section
open Gauge Ground

lemma iso_cd {n m : ℕ} {g : WireField}
    (h : (Iso n univ).mem g) (hm : m < n) :
    ContDiff ℝ m g.uncurry :=
  let ⟨_, hh⟩ := h
  contDiffOn_univ.mp (cube_contDiffOn (cube_of_le hh hm) isOpen_univ)

lemma shadow_lull {θ : Turf} {b c : Hy (Band θ)} {m} (h : Shadow b c)
    (hm : m < θ.sound - 1000) (x : Hy (V 4)) :
    Lull m (b.u.uncurry - c.u.uncurry) x := by
  obtain ⟨r, hg, hr⟩ := h.small
  refine ⟨hg.mono (fun h => (iso_cd ⟨_, h⟩ hm).contDiffAt), ?_⟩
  have : Ev (jnorm m (b.u.uncurry - c.u.uncurry) x ≤ r) :=
    hg.mono fun h => cube_jnorm (cube_of_le h hm) isOpen_univ (mem_univ _)
  ugrow [this, hr, pulse.σ_poly, (show Ev (0 ≤ jnorm m (b.u.uncurry - c.u.uncurry) x) from
    .of_forall (jnorm_nonneg ..))]
end

/-! ## After correction -/

variable [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Base] [Layout] [Layout.Suit]
    [Booth] [Keys] [Keys.Index] [Album.Base]
    [Piano] [Fill.Rim] [Fill.Data] [Next.West] [Tracks] [CutD] [FixM] [Next.East] [Door]

abbrev current (e : Cal.Env) : Arc e (Band e.θ) :=
  (FixM.arc e).pre (Door.tilt e)

abbrev post (e : Cal.Env) : Tilt e := Door.input e

abbrev inputBand (e : Cal.Env) :=
  (Piano.arc e).pre (post e)

abbrev album (e : Cal.Env) := Door.arc e

abbrev run (e : Cal.Env) (p : Hy (Cue e)) : Hy (Run e.θ) :=
  ((album e).fn p).run (show0 e).toRun

/-- Data fed into the last marking restriction. -/
structure Broadcast (e : Cal.Env) : Prop extends Preview e where
  film : ∃ f, Screening e f
  east : Album.Pictures e
  scope : Next.Eyepatch (Next.East.zone (show0 e).cap) (Ray.swap (Layout.Suit.beam e)) (show0 e).v
    ((album e).map Album.v) (((Album.guide e).pre (post e)).map Album.v) 3
  gold : FixM.Gold e
  grace : Door.Grace e
  fixed : Fixed (show0 e).toTake (inputBand e) (current e) 3
  passage : Next.Passage (show0 e).toRun (album e) 3
  sun {p : Hy (Cue e)} (hp : Disk 3 p) : Solar.Sunlit e (run e p).u
  moon {p : Hy (Cue e)} (hp : Disk 3 p) : Solar.Moonlit e ((album e).fn p)

class BroadcastAPI [Requested] : Prop where
  receive {e : Cal.Env} : Requested.valid e → Broadcast e

variable {e : Cal.Env}

theorem makeBroadcastAPI [Requested] [ScreeningAPI] [Album.Film]
    [FixM.API] [FixM.Crown] [Next.East.API] [Door.API]
    [Solar.Evening] [Solar.Night] : BroadcastAPI where
  receive he := by
    obtain ⟨f, h⟩ := ScreeningAPI.screen he
    have g := Door.grace he
    have t := (Tilt.Good.id (show (4 : ℝ) ≤ 4.5 by norm_num)).comp g.map
    exact ⟨h.toPreview, ⟨_, h⟩, Album.pictures he, (Next.East.scope he).pre g.map,
      FixM.gold he, g, (FixM.fixed he).pre t, (Next.East.passage he).pre g.map,
      fun hp => Solar.Evening.fixed he _ (t.lt _ hp), fun hp => Solar.Night.east he _ (g.map.lt _ hp)⟩

namespace Broadcast
variable (h : Broadcast e)
include h

lemma tilt : (post e).Good 3 5.4 :=
  (Tilt.Good.id (by norm_num)).comp h.grace.input

lemma door {p : Hy (Cue e)} (hp : Disk 3 p) :
    Disk 4.5 ((Door.tilt e).fn p) :=
  Disk.mono (h.grace.map.lt _ hp) (by norm_num)

lemma level : depth e < e.θ.sound - 1000 := by
  unfold depth Turf.xt Turf.sound; upar at h.play.valid.tower

lemma front : Front e 3 (current e) where
  toPreview := h.toPreview
  slot hp := h.gold.slot _ (h.door hp)
  align hp := (h.fixed.on _ hp).mono fun h => h.aligned

lemma playfield : Projectible 3 (footage (current e)) where
  sound hp := (h.fixed.u_jets.and hp).mono fun hh =>
    jets_sound hh.1 (by simpa using hh.2) h.level
  per hp := (h.fixed.on _ hp).mono fun h => periodic_iff.mp h.period

lemma stock : Stock e (Fill.rim e) := let ⟨_, g⟩ := h.film; g.stock

lemma projected : ∃ f, Projected (Fill.rim e) 3 (footage (current e))
    (preview (post e) (leader e)) f := by
  obtain ⟨_, g⟩ := h.film
  have q : Projected _ 3 (footage (inputBand e)) _ _ := g.projected.pre h.tilt
  refine ⟨_, h.playfield, q.lab, q.mask, q.leader, q.split.replace le_rfl Subset.rfl le_rfl ?_, ?_⟩
  · intro p hp x _
    simp only [sub_sub_sub_cancel_right]
    exact ⟨((h.playfield.sound hp).and (q.sound hp)).mono (fun h => LocalJet.minus (h.1 _) (h.2 _)),
      shadow_lull (h.fixed.base _ hp) h.level _,
      fun hv => shadow_lull (h.fixed.vel _ hp _ hv) h.level _⟩
  · filter_upwards [h.grace.origin, h.tilt.origin] with i ho ht
    change ((Door.arc e).fn 0).band.u.uncurry = (leader e).1 ((post e).fn 0)
    rw [ho, ht, h.leader_eq, h.base_u]
    change _ = (show0 e).u.uncurry + pulse.σ • columns e 0
    simp

end Broadcast

structure BroadcastOn (e : Cal.Env) (a : AirRoll e) : Prop
    extends Broadcast e, Viewfinder e 3 (post e) (current e) a

lemma Broadcast.on (h : Broadcast e) : ∃ a, BroadcastOn e a := by
  obtain ⟨_, g⟩ := h.projected
  obtain ⟨a, v⟩ := h.front.viewfinder h.tilt g
  exact ⟨a, {h, v with}⟩

/-! ## Pin scale

The expanding-chamber device aperture is behind a beam barrier; there
we can use expanding lead estimates *with* derivatives.
-/

def eCols (e : Cal.Env) : Cue e →ₗ[ℝ] (V 4 → Ten ℝ) :=
  Fill.flatten.comp <| Album.v.comp (beam e)

abbrev pinDial (e : Cal.Env) :=
  scaleDial (cmd e).device (P e) (pinMask e)

open MR Ha Bichar
namespace Broadcast
variable (h : Broadcast e)
include h

lemma base_v : (Album.Base.zero e).v = (show0 e).v :=
  congrArg Run.v h.zero

lemma base_v_cd : ContDiff ℝ (3 : ℕ) (show0 e).v.uncurry :=
  iso_cd h.deck.duet.union.iso (by unfold Turf.pitch Turf.sound Turf.cash; upar at h.play.valid.tower)

lemma east_cols (v) : ContDiff ℝ (3 : ℕ) (eCols e v) := by
  obtain ⟨_, hh, -⟩ := (h.east.real v (.const _)).v
  exact hh.exists.elim fun _ hw => iso_cd ⟨_, hw⟩ (by unfold Turf.xt; upar at h.play.valid.tower)

lemma pin_jet : Ev (FieldJet 3 (interior (pinMask e)) 0 (Metric.ball 0 3)
    (fun p => ((album e).fn p).v) (fun p v => ((album e).vel p v).v)) :=
  h.passage.jets.mono fun hj =>
    ⟨fun hp _ => jets_sound hj hp (by unfold Next.East.order; upar at h.play.valid.tower) _,
      fun _ => zero_period _, fun _ _ => zero_period _⟩

variable [Cal.HeaderFace]

lemma pin_zone {x} (hx : x ∈ pinMask e) :
    x ∈ Next.East.zone (show0 e).cap ∧ 1 < (Ray.swap (Layout.Suit.beam e)).ρ x := by
  have ⟨ha, hb⟩ := h.pinMask_band hx
  rw [h.cap]
  refine ⟨⟨lt_of_lt_of_le (by norm_num) ha, hb.trans_lt (by norm_num)⟩, ?_⟩
  by_contra! hl
  exact h.safe.avoids ⟨le_trans (by norm_num) ha, hb.trans (by norm_num)⟩ (hl.trans_lt (by norm_num)) hx.2

lemma lull_pin {f} (g : Next.Glint (Next.East.zone (show0 e).cap)
    (Ray.swap (Layout.Suit.beam e)) (e.θ.L - 50) f)
    {x} (hx : x ∈ interior (pinMask e)) {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    Lull 3 f y := by
  obtain ⟨hc, hb⟩ := g.off _ ((hy.mem (mem_interior_iff_mem_nhds.mp hx)).mono h.pin_zone)
  exact Lull.of_le ⟨hc, by ugrow [hb, pulse.σ_pos]⟩ (by upar at h.play.valid.tower)

variable {p : Hy (Cue e)}

lemma east_approach (hp : Disk 3 p) :
    Approach 3 (interior (pinMask e)) uf (fun _ => (run e p).v) (show0 e).v := by
  intro x hx
  refine read_val h.base_v_cd.contDiffAt (fun v => (h.east_cols v).contDiffAt) ?_
    (Disk.bound (h.tilt.lt _ hp))
  intro y hy
  rw [← h.base_v]
  exact h.lull_pin (h.scope.fn _ hp) hx hy

lemma east_vel (hp : Disk 3 p) {v : Hy (Cue e)} {v₀}
    (hv : ‖v‖ ≲ 1) (hn : Near (𝓝 v₀) ((post e).vel p v)) :
    Approach 3 (interior (pinMask e)) uf
      (fun _ => pulse.σ⁻¹ • ((album e).vel p v).v) (beam e v₀).v := by
  intro x hx
  exact read_vel (fun v => (h.east_cols v).contDiffAt)
    (fun _ hy => h.lull_pin (h.scope.grad _ hp (.tangent v) hv) hx hy) hn

variable [KeyAPI]

omit [Cal.HeaderFace] in
lemma pins_base (pe : e.pinned = true) : Pins (cmd e).device (P e) (pinMask e) (show0 e).v := by
  have k := h.toStory.cover
  refine ⟨{h.stereo.1.armed pe with through := ?_}, h.stereo.1.shape_pos pe,
    fun _ _ => h.base_v_cd.contDiffAt,
    fun _ hx => (k.metricE _ (pinMask_sub _ (interior_subset hx))).1.sliced⟩
  intro w hw
  have t := (h.pin pe).through w hw
  rw [← h.period] at t
  exact (t.congr (fun _ hx => (k.agreeE _ (pinMask_sub _ (interior_subset hx))).symm)).1

variable [MR.Optics]

lemma pins (pe : e.pinned = true) (hp : Disk 3 p) :
    Ev (Pins (cmd e).device (P e) (pinMask e) (run e p).v) := by
  refine (h.pins_base pe).persists (h.east_approach hp)
    ((h.pin_jet.and hp).mono fun h => h.1.clean (by simpa using h.2)) ?_
  exact (h.passage.passport _ hp).mono fun hh x hx =>
    (Reduced.sliced_decode _).mpr (hh.studio.good _ _
      (h.toStory.cover.east (pinMask_sub _ (interior_subset hx))))

end Broadcast

abbrev bvec (p : Cue e) := p.2.2.2

namespace Broadcast
variable (h : Broadcast e)
include h

lemma b_velocity {p : Hy (Cue e)} (hp : Disk 3 p) {v : Hy (Cue e)} (hv : ‖v‖ ≲ 1)
    (i : Fin (Keys.b e)) (m) (hm : (Keys.bkey e i).val = m) :
    ∃ v₀, Near (𝓝 v₀) ((post e).vel p v) ∧
      Near (𝓝 (Album.meter e (beam e v₀) m)) (bvec v i) := by
  obtain ⟨v₀, hv₀⟩ := near_of_bound (h.tilt.safe _ _ hp hv)
  refine ⟨v₀, hv₀, ?_⟩
  rw [← hm, h.track.b]
  refine (hv₀.snd.snd.snd.map_nhds (continuous_apply i).continuousAt).congr ?_
  exact (h.grace.other.and hp).mono fun h => congrFun ((h.1 _ (by simpa using h.2)).2 v) _

lemma pin_tone [Cal.HeaderFace] [KeyAPI] [MR.Optics]
    (i : Fin (Keys.b e)) (hm : (Keys.bkey e i).val = .pin) :

    Tone 3 (fun p => bvec p i)
      (fun p => (pinDial e).reading ((album e).fn p).v 0)
      (fun p v => (pinDial e).velocity ((album e).fn p).v 0 ((album e).vel p v).v 0) := by
  have pe : e.pinned = true := h.keyed.pinned.symm.trans
    ((pin_mem_board _ ∅).mp (hm ▸ (Keys.bkey e i).property))
  refine Dial.tone (z := 0) (dz := 0) h.pin_jet (.of_forall keyJets_empty) ?_
    (fun p hp => (h.pins_base pe).moving (h.east_approach hp) (h.pins pe hp)) ?_
  · filter_upwards [h.grace.origin] with j hj
    rw [album, hj, h.base_v]; exact h.stereo.2.pin pe
  · intro p v hp hv
    obtain ⟨v₀, hn, hb⟩ := h.b_velocity hp hv i _ hm
    exact ⟨_, 0, zero_period _, h.east_vel hp hv hn, fun _ hk => hk.elim, hb⟩

end Broadcast

/-! ## Color outputs -/

abbrev rowDial (e : Cal.Env) :=
  colorDial (cmd e).job (cmd e).kit keyhole

def sliders (e : Cal.Env) (k : Hb.Knob) : Cue e →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.proj k).comp <| Album.knobs.comp (beam e)

def knobs (e : Cal.Env) : Hy (Cue e → Hb.Knob → ℝ) :=
  fun p => ((album e).fn p).knobs
def dknobs (e : Cal.Env) : Hy (Cue e → Cue e → Hb.Knob → ℝ) :=
  fun p v => ((album e).vel p v).knobs

namespace Broadcast
variable (h : Broadcast e)
include h

lemma knobs_jet :
    Ev (KeyJets ↑(cmd e).job.keys (Metric.ball 0 3) (knobs e) (dknobs e)) := by
  filter_upwards [h.tilt.jets] with i hj k _
  let a := (Album.Base.zero e).knobs k
  let L := pulse.σ • sliders e k
  have t : Jets .ofNorm univ (fun p => a + L p) (fun _ v => L v) :=
    Jets.of_contDiffOn isOpen_univ (contDiff_const.add L.contDiff).contDiffOn
      (fun _ _ => by rw [fderiv_const_add, L.fderiv])
  exact t.comp hj (fun _ _ => trivial)

lemma inactive [UIdx] (p v : Cue e) (k) (hk : k ∉ (cmd e).job.knobs) :
    dknobs e p v k = 0 := by
  change pulse.σ • (beam e _).knobs k = 0
  rw [h.track.inactive _ k hk, smul_zero]

lemma knobs_zero : Ev (knobs e 0 = (cmd e).knobs) := by
  filter_upwards [h.grace.origin] with i hi
  rw [knobs, album, hi, h.track.knobs]

lemma knobs_near {p : Hy (Cue e)} (hp : Disk 3 p) :
    Hb.TendsKnobs (cmd e).job uf (fun _ => knobs e p) (cmd e).knobs := by
  obtain ⟨q, hq⟩ := Disk.near (h.tilt.lt _ hp)
  have hn : Near (𝓝 0) pulse.σ := near_zero_iff.mpr (by ugrow [σ_small])
  intro k _
  have ht := (Near.const ((Album.Base.zero e).knobs k)).add
    (hn.smul (hq.map_nhds (sliders e k).continuous.continuousAt))
  rw [zero_smul, add_zero] at ht
  rw [← h.track.knobs]
  exact ht

lemma base_b (r) (a : Album e.θ) :
    Album.meter e a (.row r) =
      (rowDial e r).velocity (show0 e).u (cmd e).knobs a.band.u a.knobs := by
  rw [Album.meter, Run.doutputs, Cmd.drow, h.keyed.slip, h.keyed.tilt]; rfl

end Broadcast

namespace BroadcastOn
variable {a : AirRoll e} (h : BroadcastOn e a)
include h

lemma marked_jet :
    Ev (FieldJet (1+(cmd e).job.loss) (interior keyhole) (cmd e).job.P
      (Metric.ball 0 3) a.fn a.vel) := by
  rw [h.job_P]
  exact h.air_jet.mono fun hh => hh.weaken h.loss_le_depth (subset_univ _) Subset.rfl

variable {p : Hy (Cue e)}

lemma clean (hp : Disk 3 p) :
    Ev (Clean (1+(cmd e).job.loss) univ (a.fn p)) :=
  (h.air_jet.and hp).mono fun hh => (hh.1.clean (by simpa using hh.2)).of_le h.loss_le_depth

lemma good_air (hp : Disk 3 p) :
    Ev (∀ x ∈ interior keyhole, Reduced.Good ((a.fn p).uncurry x)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨k, t, ht⟩ := adjustTime h.pos (x 0)
  have hr : Ev (rad (sp x) ≤ 0.133) :=
    hx.mono fun hx => le_trans (le_of_lt (interior_subset hx : x ∈ keyhole)) (by norm_num)
  obtain ⟨y, hy⟩ := exists_near_of_norm_le (hr.mono fun hr => (norm_le_rad _).trans hr)
  have hc := (h.approach hp _ trivial).tendsto_apply (nearTX ht hy).tendsto
  have hb : Reduced.Good ((show0 e).u.uncurry (tx t y)) := by
    rw [Ground.uncurry_tx]
    exact h.play.studio.good t y (le_of_tendsto (hy.map_nhds continuous_rad.continuousAt) hr)
  filter_upwards [hc.eventually (Reduced.isOpen_good.eventually_mem hb), h.sky.per hp] with i hc h
  rw [tx_echo, tx_sp] at hc
  change Reduced.Good (a.reel.1 p x)
  rwa [← periodic_shift h x k]

lemma marked_approach (hp : Disk 3 p) :
    Approach (1+(cmd e).job.loss) (interior keyhole) uf (fun _ => a.fn p) (show0 e).u :=
  fun _ _ => ((h.approach hp).of_le h.loss_le_depth) _ trivial

variable [KeyAPI] [Hb.MarkAPI]

lemma colored (hp : Disk 3 p) :
    Ev (Colored (cmd e).job (cmd e).kit keyhole (a.fn p) (knobs e p)) := by
  have hp' : Ev (p ∈ Metric.ball 0 3) := by simpa [Disk] using hp
  exact h.locked.persists (h.marked_approach hp) (h.knobs_near hp)
    ((h.marked_jet.and hp').mono fun h => h.1.periodic h.2)
    ((h.marked_jet.and hp').mono fun h => h.1.clean h.2)
    ((h.good_air hp).mono fun h x hx => (Reduced.sliced_decode _).mpr (h x hx))

lemma row_tone (i : Fin (Keys.b e)) (r) (hr : r ∈ (cmd e).job.rows)
    (hm : (Keys.bkey e i).val = .row r) :
    Tone 3 (fun p => bvec p i)
      (fun p => (rowDial e r).reading (a.fn p) (knobs e p))
      (fun p v => (rowDial e r).velocity (a.fn p) (knobs e p) (a.vel p v) (dknobs e p v)) := by
  refine Dial.tone h.marked_jet h.knobs_jet ?_
    (fun _ hp => h.locked.moving (h.marked_approach hp) (h.knobs_near hp) (h.colored hp) hr) ?_
  · filter_upwards [h.zero_air, h.knobs_zero] with j ha hk
    rw [ha, hk]; exact h.locked.row_zero hr
  · intro p v hp hv
    obtain ⟨v₀, hn, hb⟩ := h.b_velocity hp hv _ _ hm
    rw [h.base_b] at hb
    refine ⟨_, _, show Function.Periodic _ (cmd e).job.P from h.job_P.symm ▸ h.periodic v₀,
      fun _ _ => (h.velocity hp hv hn).of_le h.loss_le_depth _ trivial, fun k _ => ?_, hb⟩
    refine (hn.map_nhds (sliders e k).continuous.continuousAt).congr ?_
    exact pulse.σ_pos.mono fun hs => (inv_smul_smul₀ hs.ne' _).symm

end BroadcastOn

/-! ## Trim -/

def panel (a : AirRoll e) : Hy (Cue e → Meter → ℝ) :=
  fun p m => match m with
  | .pin => (pinDial e).reading ((album e).fn p).v 0
  | .row r => (rowDial e r).reading (a.fn p) (knobs e p)
  | _ => 0

def dpanel (a : AirRoll e) : Hy (Cue e → Cue e → Meter → ℝ) :=
  fun p v m => match m with
  | .pin => (pinDial e).velocity ((album e).fn p).v 0 ((album e).vel p v).v 0
  | .row r => (rowDial e r).velocity (a.fn p) (knobs e p) (a.vel p v) (dknobs e p v)
  | _ => 0

structure Capture (e : Cal.Env) (a : AirRoll e) (p : Hy (Cue e)) : Prop
    extends BroadcastOn e a where
  disk : Disk 3 p
  null : Ev (∀ m ∈ Keys.bn e, panel a p m = 0)
  rank : Ev (∀ b : Meter → ℝ, ∃ v, ∀ m ∈ Keys.bn e, dpanel a p v m = b m)

namespace BroadcastOn
variable [Cal.HeaderFace] [KeyAPI] [Hb.MarkAPI] [MR.Optics]
variable {a : AirRoll e} (h : BroadcastOn e a)
include h

lemma panel_siren :
    Siren 3 bvec (fun p i => panel a p (Keys.bkey e i)) (fun p v i => dpanel a p v (Keys.bkey e i)) := by
  refine Tone.chorus fun i => ?_
  have hm := (Keys.bkey e i).property
  cases hb : (Keys.bkey e i).val with
  | pin => exact h.pin_tone _ hb
  | row r => exact h.row_tone _ _ (by simpa [hb, Keys.bn] using hm) hb
  | alloc => simp [hb, Keys.bn] at hm

lemma capture :
    ∃ t : Tilt e, t.Good 2 3 ∧ ∀ p : Hy (Cue e), Disk 2 p → Capture e a (t.fn p) := by
  have hs := h.panel_siren.trim_b (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  obtain ⟨t, ht, hz⟩ := hs.tilt
  refine ⟨t, ht, fun p hp => ⟨h, ht.lt _ hp, ?_, ?_⟩⟩
  · unfold Disk at hp
    filter_upwards [hp, hz] with i hp hz m hm
    simpa using congrFun (hz p (by simpa)).1 ((Keys.bkey e).symm ⟨m, hm⟩)
  · filter_upwards [ht.lt _ hp, hs.surj] with i hp hs b
    obtain ⟨v, hv⟩ := hs (t.fn p) (by simpa) (fun i => b (Keys.bkey e i))
    exact ⟨v, fun m hm => by simpa using congrFun hv ((Keys.bkey e).symm ⟨m, hm⟩)⟩

end BroadcastOn

class CaptureAPI [Requested] : Prop where
  find {e : Cal.Env} : Requested.valid e →
    ∃ (a : AirRoll e) (t : Tilt e), t.Good 2 3 ∧ ∀ p : Hy (Cue e), Disk 2 p → Capture e a (t.fn p)

theorem makeCaptureAPI [Requested] [BroadcastAPI]
    [Cal.HeaderFace] [KeyAPI] [Hb.MarkAPI] [MR.Optics] : CaptureAPI where
  find he :=
    let ⟨a, ha⟩ := (BroadcastAPI.receive he).on
    ⟨a, ha.capture⟩

/-! ## Mounted reading on air -/

def screen (a : AirRoll e) (p : Hy (Cue e)) : Hy (Set (V 4)) :=
  window (current e) a p

def canvas (a : AirRoll e) (p : Hy (Cue e)) : Hy Met :=
  met (a.fn p)

def script (a : AirRoll e) (p : Hy (Cue e)) : Hy Hb.Program :=
  let c := cmd e
  (c.kit.scan c.job (canvas a p) (knobs e p) 0).update c.job (canvas a p) (knobs e p) (baseSite e).program

namespace Capture
variable {a : AirRoll e} {p : Hy (Cue e)} (h : Capture e a p)
include h
local notation "g" => canvas a p
local notation "w" => screen a p

lemma aperture : Sleeve e w := h.sleeve h.disk

lemma agrees : Ev (Agree w (a.fn p) (run e p).u) :=
  h.aperture.isOpen.mono fun _ _ hx => (Viewfinder.transmit (arc:=current e) (interior_subset hx)).1

variable [Cal.HeaderFace]

lemma keeps : Ev ((cmd e).rack.keep ⊆ interior w) := by
  filter_upwards [h.aperture.isOpen, h.aperture.keeps h.toFloorPlan] with i ho hk
  exact (h.rack.trans hk).trans ho.interior_eq.ge

variable [KeyAPI] [Hb.MarkAPI]

lemma tuned : Ev (readD (cmd e).rack (a.fn p) = 0) := by
  filter_upwards [h.colored h.disk, h.agrees, h.keeps, h.gold.prize _ (h.door h.disk)] with i hc he hk hp
  exact (he.read hc.licensed hk).trans hp.tune

lemma mounting :
    Ev (Locked (cmd e).job (cmd e).kit keyhole (a.fn p) (knobs e p) (script a p)) := by
  filter_upwards [h.colored h.disk, h.clean h.disk, h.tuned, h.null] with i hc hj ht hn
  exact ⟨hc, Hb.MarkAPI.solve hc.works hc.accepts
    (fun n hn => congrFun ht ⟨_, hn⟩) (fun r hr => hn (.row r) ((row_mem_board ..).mpr hr)) _, hj⟩

lemma clean_pair : Ev (∀ v, Clean (1+(cmd e).job.loss) univ (a.vel p v) ∧
    Function.Periodic (a.vel p v) (cmd e).job.P ∧
    Agree w (a.vel p v) ((album e).vel p v).band.u ∧
    diffD (cmd e).rack (a.fn p) (a.vel p v) = 0) := by
  have hp : Ev (p ∈ Metric.ball 0 3) := by simpa [Disk] using h.disk
  filter_upwards [hp, h.colored h.disk, h.air_jet, h.gold.vel _ (h.door h.disk), h.agrees, h.keeps]
    with i hp hc hj hv he hk v
  have ha : Agree w (a.vel p v) ((album e).vel p v).band.u :=
    fun _ hx => (Viewfinder.transmit (arc:=current e) (interior_subset hx)).2 v
  exact ⟨(hj.vel_clean hp v).of_le h.loss_le_depth,
    h.job_P.symm ▸ hj.vel hp v, ha,
    (he.diff ha hc.licensed hk (((hj.vel_clean hp v).of_le h.hundred).mono
      (subset_univ _))).trans (hv _).2⟩

omit [Cal.HeaderFace] [Hb.MarkAPI] in
lemma det_rank : Ev (DetRank (1+(cmd e).job.loss) (cmd e).job.P (cmd e).rack (a.fn p)) := by
  refine DetRank.persists ?_ (by unfold Hb.Job.loss; omega) h.licensed
    (fun _ _ => (h.approach h.disk).of_le h.hundred _ trivial)
  intro b
  let x : Cue e := (0, b ∘ Keys.dkey e, 0, 0)
  refine ⟨(beam e x).band.u,
    fun _ _ => (h.columns_cd x).contDiffAt.of_le (by exact_mod_cast h.loss_le_depth),
    h.job_P.symm ▸ h.periodic _, ?_⟩
  exact funext fun i => by
    obtain ⟨j, rfl⟩ := (Keys.dkey e).surjective i
    exact h.track.d x j
end Capture

/-! ## Finishing by narrowing -/

/-- Remaining geometric requirements. The program is already mounted
on air; this is needed before mounting at the physical metric.
No velocity requirements here. -/
structure Readback (e : Cal.Env) (a : AirRoll e) (p : Hy (Cue e)) [UIdx] (s : Cal.Site) : Prop where
  protects : Hb.protectedRays (cmd e).job.c (canvas a p) (script a p) ⊆ screen a p
  period_data : s.p = (baseSite e).p
  g : s.g = plant (baseSite e).g (show0 e).u (show0 e).v (run e p).u (run e p).v
  program : s.program = script a p
  story : Story e true ⟨run e p, s⟩
  hem : Hem e true ⟨run e p, s⟩
  witness : Render.Witness (Cyl.cut 0.196) s.g
  marks : Cal.SiteMarks e s
  centered : e.pinned = true →
    (cmd e).device.Centered s.e s.P (Pin.cage e.K) ((cmd e).device.state s.e s.P)
  tangent : e.pinned = true → Pin.Tangency s.e s.P e.K ((cmd e).device.state s.e s.P)

class ReadbackAPI [Requested] : Prop where
  read {e : Cal.Env} {a : AirRoll e} {p : Hy (Cue e)} :
    Requested.valid e → Capture e a p → Ev (∃ s, Readback e a p s)

variable [Cal.HeaderFace] [KeyAPI] [Hb.MarkAPI] [Hb.TransitionAPI]

lemma Capture.portrait {a : AirRoll e} {p : Hy (Cue e)} (h : Capture e a p) (hs : Ev (∃ s, Readback e a p s)) :
    Ev (∃ s c, Portrait e (show0 e) (cmd e) ((album e).fn p) ((album e).vel p) s c) := by
  have hp : Ev (p ∈ Metric.ball 0 3) := by simpa [Disk] using h.disk
  filter_upwards [hs, h.mounting, h.aperture.isOpen, h.aperture.sub, h.keeps, h.det_rank, h.agrees,
    h.clean_pair, h.rank, h.field_jet, hp]
    with i hs hm ho hs' hk hd he hv hr hj hp
  obtain ⟨s, r⟩ := hs
  obtain ⟨k, z, hl, hw, hz⟩ := hm.narrow hs' (r.protects.trans ho.interior_eq.ge) e.θ.S
  refine ⟨s, ⟨_, k, (cmd e).device, z, 0, 0⟩, r.period_data, r.g, r.story, r.hem, r.witness, r.marks,
    ⟨?_, rfl, rfl, hz, hw, ?_, r.centered, r.tangent⟩, rfl, ?_, ?_⟩
  · exact h.job_eq.trans (congrArg e.job r.story.period)
  · rw [r.program]
    refine (hl.place ?_ ?_).mono hs'
    · rw [h.job_P]; exact r.story.aligned.periodic_g
    · exact fun _ hx => (he.metEq hx).trans (r.story.cover.agreeI _ (hs' (interior_subset hx))).eq_of_nhds.symm
  · intro du hc hp i j eq
    obtain rfl : i = j := Subtype.ext eq
    exact congrFun (hm.detuning hl hs' hk he hc (h.job_P.symm ▸ hp)) i
  · intro b
    obtain ⟨v, hb⟩ := hr b
    obtain ⟨hc, hp', ha, h0⟩ := hv v
    obtain ⟨dk, hk', he'⟩ := hm.rows hl hs' hd he hc hp' h0 ha
      (h.job_P.symm ▸ hj.periodic hp) (h.job_P.symm ▸ hj.vel hp v)
      (h.inactive p v)
    refine ⟨v, dk, hk', ?_⟩
    rintro (r|j|_) hmem
    · exact (he' r ((row_mem_board ..).mp hmem)).trans (hb _ hmem)
    · simp at hmem
    · exact hb _ hmem

theorem makeShutterAPI [Requested] [CaptureAPI] [ReadbackAPI] : ShutterAPI where
  shoot he := by
    obtain ⟨a, t, ht, ha⟩ := CaptureAPI.find he
    refine ⟨t, ht, fun p hp => ?_⟩
    have h := ha p hp
    exact h.portrait (ReadbackAPI.read he h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeBroadcastAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeCaptureAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeShutterAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics
