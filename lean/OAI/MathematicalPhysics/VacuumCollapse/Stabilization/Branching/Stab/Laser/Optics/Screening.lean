module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.SirenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Develop
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Globe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Port
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

open scoped Names

open_stabilization_methods

/-!
# Screening the canonical round

We establish the hypotheses of the taper construction from exterior
and fill estimates and glue the screening to the canonical representative.
This is the first exit for optical estimates (Ho2).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra
open Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.EAlg SmoothBranching.EAlg Port.Control Port.Control.Base
open Album.Base (zero beam venue)
open scoped Topology ContDiff SmoothBranching.FastInstances

lemma near_of_bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {x : Hy E}
    (hx : ‖x‖ ≲ 1) : ∃ x₀, Near (𝓝 x₀) x :=
  let ⟨C, _, h⟩ := hx
  exists_near_of_norm_le (C := C) (h.mono fun h => by simpa using h)

section
variable {E : Type*} [NormedAddCommGroup E] {r : ℝ} {x : Hy E}
lemma Disk.mono {R} (hx : Disk r x) (h : r ≤ R) : Disk R x :=
  Filter.Eventually.mono hx fun _ hx => hx.trans_le h

lemma Disk.zero (h : 0 < r) : Disk r (0 : Hy E) := .of_forall (by simpa using h)

lemma Disk.near [ProperSpace E] (hx : Disk r x) : ∃ x₀, Near (𝓝 x₀) x :=
  exists_near_of_norm_le (Filter.Eventually.mono hx fun _ hx => hx.le)

lemma Disk.bound (hx : Disk r x) : ‖x‖ ≲ 1 :=
  (.of_le (.of_forall (norm_nonneg _)) (Filter.Eventually.mono hx fun _ hx => hx.le) : ‖x‖ ≲ r).trans (.const _)
end

lemma lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x y : Hy E} {x₀ : E} {f : E → F}
    (hf : ContDiffAt ℝ 1 f x₀) (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 x₀) y) :
    ‖f x - f y‖ ≲ ‖x-y‖ := by
  obtain ⟨C, U, hU, h⟩ := hf.exists_lipschitzOnWith
  refine (Bound.of_le (.of_forall (norm_nonneg _))
    (((hx.mem hU).and (hy.mem hU)).mono fun h' => h.norm_sub_le h'.1 h'.2)).trans ?_
  ugrow []

lemma periodic_iff {E : Type*} {P : ℝ} {u : Ground E} :
    Function.Periodic u P ↔ Function.Periodic u.uncurry (tx P 0) := by
  have sh (t y) : u.uncurry (tx t y + tx P 0) = u (t + P) y := by
    rw [← tx_echo, Ground.uncurry_tx]
  exact ⟨fun h x => by rw [← tx_sp x, sh, h, Ground.uncurry_tx],
    fun h t => funext fun y => by rw [← sh, h, Ground.uncurry_tx]⟩

variable [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Base] [Layout] [Layout.Suit]
    [Booth] [Keys] [Keys.Index] [Album.Base]

/-! ## Preview -/

def columns (e : Cal.Env) : Cue e →ₗ[ℝ] (V 4 → Ten ℝ) :=
  Fill.flatten.comp <| Band.u.comp <| Album.band.comp (beam e)

/-- The base apparatus and modulation data. -/
structure Preview (e : Cal.Env) : Prop extends Brief e where
  deck : Decking e false (show0 e)
  zero : (Album.Base.zero e).run (show0 e).toRun = (show0 e).toRun
  frame_smooth : ContDiff ℝ ∞ (show0 e).frame
  track : Album.Track e
  columns_cd (p) : ContDiff ℝ (depth e) (columns e p)
  periodic (p) : Function.Periodic (beam e p).band.u (P e)

variable {e : Cal.Env}

namespace Preview
open SmoothBranching.Extensions

variable (h : Preview e)
include h

lemma base_u : (Album.Base.zero e).band.u = (show0 e).u :=
  congrArg (fun r => r.u) h.zero

lemma play : (show0 e).On := h.deck.duet.play

lemma leader_eq : @leader _ _ e = @backing _ _ _ _ _ _ (show0 e).u.uncurry (columns e) := by
  rw [← h.base_u]; rfl

lemma base_cd : ContDiff ℝ (depth e) (show0 e).u.uncurry := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rw [← tx_sp x]
  exact (h.play.smooth _ trivial _).of_le (by exact_mod_cast (show depth e ≤ e.θ.xt / 10 by unfold depth; omega))

lemma sound (p : Hy (Cue e)) (x : Hy (V 4)) : Ev (Sound (depth e) (leader e) p x) := by
  rw [h.leader_eq]
  exact backing_sound (.of_forall h.base_cd.contDiffAt)
    (.of_forall (by intro _ v; exact (h.columns_cd v).contDiffAt))

lemma leader_projectible (r) : Projectible r (leader e) where
  sound {p} _ := ev_forall.mpr (h.sound p)
  per {p} _ := .of_forall (by
    intro
    rw [h.leader_eq]
    exact (periodic_iff.mp h.play.period).add
      ((periodic_iff.mp (h.periodic p)).comp (pulse.σ • ·)))

lemma per_frame : Function.Periodic (show0 e).frame (P e) := h.play.aligned.periodic
lemma ok_frame (t) : ((show0 e).frame t).OK := (h.play.aligned.good t).ok

variable [Cal.HeaderFace] [Frame.ReadingAPI]

lemma red_at (t) : ((show0 e).frame t).X 0 = (red e t).1 := by
  have H := h.aligned.facts.pRay_eq t
  rw [h.seam, h.header.pRay_red] at H
  exact congrArg Prod.fst H

lemma clean_line : ContDiff ℝ ∞ (fun t => (red e t).1) := by
  simp only [← h.red_at]
  exact contDiff_iff_contDiffAt.mpr fun _ => Frame.Slot.cd_X h.frame_smooth.contDiffAt contDiffAt_const

lemma cd_distance : ContDiff ℝ ∞ (distance e) :=
  contDiff_id.sp.sub (h.clean_line.comp (by fun_prop))

omit [Cal.HeaderFace] [Frame.ReadingAPI] in
lemma frame_near {t₀} {t : Hy ℝ} (ht : Near (𝓝 t₀) t) :
    Near (𝓝 ((show0 e).frame t₀)) ((show0 e).frame t) :=
  ht.map_nhds h.frame_smooth.continuous.continuousAt

omit [Cal.HeaderFace] [Frame.ReadingAPI] in
lemma frame_finite (t : Hy ℝ) :
    ∃ a, Near (𝓝 ((show0 e).frame a)) ((show0 e).frame t) := by
  obtain ⟨k, t₀, ht⟩ := adjustTime h.pos t
  exact ⟨t₀, (h.frame_near ht).congr (.of_forall (h.per_frame.int_mul k t))⟩

lemma coord_small {x : Hy (V 4)} (hx : ‖distance e x‖ ≺ 1) :
    ‖(show0 e).view.coord x‖ ≲ ‖distance e x‖ := by
  obtain ⟨a, ha⟩ := h.frame_finite (x 0)
  let s : Hy _ := (show0 e).frame (x 0)
  have hp : Near (𝓝 (red e a).1) (s.X 0) :=
    h.red_at a ▸ ha.map_nhds (Frame.Slot.cd_X (k := 1) contDiffAt_id contDiffAt_const).continuousAt
  have hs : Near (𝓝 (red e a).1) (sp x) :=
    hp.trans_dist (near_zero_iff.mpr (by
      simp only [dist_eq_norm', s, h.red_at]
      exact hx))
  have hl := lip (Frame.Slot.cd_inv contDiffAt_fst contDiffAt_snd (h.ok_frame a))
    (ha.prodMk hs) (ha.prodMk hp)
  simp only [s, (h.ok_frame _).inv_X, sub_zero, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at hl
  simp only [h.red_at] at hl; exact hl

end Preview

/-! ## Extracting the fast profiles -/

open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior Exterior.Wrap

section
variable [Plan] [Mount] [Aperture.Data] [Wrap.Data]

abbrev snaps (e : Cal.Env) :=
  Metadata e (Exterior.board e) (show0 e).ref (Layout.Suit.beam e).φ

omit [Plan] [Mount] [Aperture.Data] [Wrap.Data] in
attribute [local instance] makeThreats in
lemma Preview.clear (h : Preview e) {x} (hx : x ∉ smoke e) : x ∈ (Layout.fleet e).clear := by
  intro i k h'
  have g := h.layout.safe.full.toLocalOK
  exact hx (subset_closure ⟨i, k, g.diamond_closure _ g.six_lt_maxT le_rfl h'⟩)

variable [Cal.HeaderFace] [Frame.ReadingAPI]
variable {p : Hy (Cue e)} {x : Hy (V 4)}
local notation "board₀" => Exterior.board e
local notation "light" => fast e
local notation "shutter" => Aperture.band e

lemma Preview.ready (h : Preview e)
    (g : General e board₀ (Layout.Suit.beam e).φ p x) :
    ReadyToTaper (depth e) (distance e) (footage shutter - leader e) light p x where
  cd := g.fast_joint _
  dim hx := by
    have k : depth e + 1 ≤ e.θ.S / 80 := by unfold depth Turf.xt; upar at h.play.valid.tower
    have d := h.coord_small (x := x) (by ugrow [hx, a_small, pulse.a_pos])
    have hj := (g.fast_small (show ‖(show0 e).view.coord x‖ ≲ pulse.a by ugrow [d, hx, pulse.a_pos])).of_le
      (.of_forall k)
    have l : depth e + 1 + 6 ≤ e.θ.S / 10 := by unfold depth Turf.xt; upar at h.play.valid.tower
    have ha : Ev (pulse.a ^ (e.θ.S/10) ≤ pulse.a ^ (depth e + 1 + 6)) := by
      have hb : Ev (pulse.a < 1) := by ugrow [a_small]
      filter_upwards [hb, pulse.a_pos] with _ ha hp
      exact pow_le_pow_of_le_one hp.le ha.le l
    exact hj.mono (.of_le (pulse.a_pos.mono fun hp => by positivity) ha)

  wisp := ⟨_, by ugrow [pulse.K_pos, pulse.a_sub], g.fast_zoom.of_le (.of_forall (by omega))⟩
  error := by
    let m := e.θ.S / 2
    let slowDiff : Hy (Cue e × V 4 → Ten ℝ) := fun z => (rep e z.1).g z.2 - guideU e z.1 z.2
    let rem : Hy (Cue e × V 4 → Ten ℝ) := fun z => u e z.1 z.2 - ((rep e z.1).g z.2 + light z.1 z.2)
    have hs : Lull m slowDiff (p, x) := ⟨g.slow.1, g.slow.2⟩
    have hr : jnorm m rem (p, x) ≺[pulse.poly] 1 := g.eval.2
    have hr' : Lull m rem (p, x) := ⟨g.eval.1, by ugrow [hr, pulse.σ_poly]⟩
    refine Lull.of_le ((hs.sub (Lull.zero.sub hr')).congr ?_) ?_
    · exact .of_forall (by
        intro
        refine Eventually.of_forall fun z => ?_
        change (u e z.1 z.2 - guideU e z.1 z.2) - light z.1 z.2 =
          slowDiff z - (0-rem z)
        dsimp only [slowDiff, rem]
        abel)
    · unfold m depth Turf.xt
      upar at h.play.valid.tower

lemma Preview.negative (h : Preview e) (g : snaps e) :
    Negative e (Plan.mold e) (Aperture.view e) shutter (Z e) light where
  warp {p} hp x := by
    have r := (g.pose p hp).reg
    exact ⟨by simpa only [jnorm_zero, Budget.bound_base] using (r.backward x 0).bound,
      ((r.time (Z e p x)).and r.right).mono fun h => by
        rw [← h.1, h.2 x],
      r.rates,
      r.coord.mono fun h => congrFun h x⟩
  cont hp x := ((g.pose _ hp).reg.backward x 0).cd.mono fun h => by
    rw [← sub_add_cancel (joint (Z e)) Prod.snd]
    exact h.continuousAt.add continuousAt_snd
  periodic hp := (g.pose _ hp).reg.coord_periodic
  field {p x} hp hx := by
    have ho : Ev (x ∈ outside e board₀ p) := hx.mono fun hx => ⟨hx.1, h.clear hx.2⟩
    have hi := g.pose p hp
    have hr := hi.general x ho
    refine ⟨?_, ?_, h.ready hr⟩
    · filter_upwards [hi.shift, ho] with i hs ho
      change light p (x + tx (board₀).P 0) = _
      simp only [fast, Pi.smul_apply, Function.comp_apply, WJ.angle, hs.φ _ ho]
      have hh := hs.amp (WJ.angle (rep e p).φ pulse.K⁻¹ x) ho
      congr 1
      simpa only [WJ.angle, Prod.mk_add_mk, add_zero] using hh

    · have hk : Ev (∀ θ, (rep e p).amp (x, θ) ≠ 0 → Z e p x ∈ lanes e) :=
        ev_forall.mpr fun _ => ev_imp.mpr fun h => (hr.support _ h).1
      exact hk.mono fun hk hn => by
        simp only [fast, Pi.smul_apply, Function.comp_apply, WJ.angle,
          not_ne_iff.mp (mt (hk _) hn), smul_zero]
  origin {x} hx := by
    filter_upwards [g.origin, hx] with i ho hx
    simp only [fast, Pi.smul_apply, Function.comp_apply, WJ.angle,
      (ho.2 x ⟨hx.1, h.clear hx.2⟩).2.2, smul_zero]

end

/-! ## Frame estimate

The wrap estimates follow the slots relative to the campaign columns; so
we also use local boundedness of the column slots. We recover their
regularity here directly from the wrap estimates at fixed parameters.
-/

def ribbons (e : Cal.Env) : Cue e →ₗ[ℝ] (ℝ → Cusp.Slots e.θ) :=
  Band.slots.comp <| Album.band.comp (beam e)

lemma Preview.ribbon_guide (h : Preview e) [UIdx] (p : Cue e) :
    guideSlots e p = (show0 e).slots + pulse.σ • ribbons e p := by
  have he : (Album.Base.zero e).band.slots = (show0 e).slots := congrArg (fun r => r.slots) h.zero
  rw [← he]; rfl

section
variable [Plan] [Mount] [Aperture.Data] [Wrap.Data]

lemma Preview.cd_ribbon (h : Preview e) (g : snaps e) (t) (v : Cue e) :
    ContDiffAt ℝ 0 (ribbons e v) t := by
  let a := (1 + ‖v‖)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hp : ‖a • v‖ < 6 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    unfold a
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith [norm_nonneg v]
  let p := a • v
  have r := (g.pose p (.of_forall hp)).reg
  have ht := (r.tends_slots t).of_le (show 0 ≤ _ by simp)
  obtain ⟨i, hc, hd, hσ⟩ := (( (tendsto_id.prodMk tendsto_const_nhds).eventually
    (ht.eventually_contDiffAt le_rfl (by simp))).and ((r.slot t 0).1.and pulse.σ_pos)).exists
  have he : ContDiffAt ℝ 0 (guideSlots e p) t := by
    rw [← sub_sub_cancel (slots e p) (guideSlots e p)]
    exact hc.sub (hd.comp t (contDiffAt_const.prodMk contDiffAt_id))
  have hw : ContDiffAt ℝ 0 ((pulse.σ * a) • ribbons e v) t := by
    rw [mul_smul, ← map_smul, ← add_sub_cancel_left (show0 e).slots (pulse.σ • ribbons e p), ← h.ribbon_guide]
    exact he.sub ht.contDiffAt
  rw [← inv_smul_smul₀ (mul_ne_zero hσ.ne' ha.ne') (ribbons e v)]
  exact contDiffAt_const.smul hw

lemma Preview.slot (h : Preview e) (g : snaps e) {p : Hy (Cue e)} (hp : Disk 6 p)
    {t₀} {t : Hy ℝ} (ht : Near (𝓝 t₀) t) :
    ‖frame e p t - (show0 e).frame t‖ ≲ pulse.σ := by
  obtain ⟨v, hp'⟩ := hp.near
  have hb : ‖ribbons e p t‖ ≲ 1 :=
    near_norm_le ((track_cont (h.cd_ribbon g t₀) hp'.tendsto).tendsto_apply ht.tendsto)
  have hw : ‖guideSlots e p t - (show0 e).slots t‖ ≲ pulse.σ := by
    have he : ∀ [UIdx], _ := fun {_} => h.ribbon_guide p
    simp only [he, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    ugrow [hb]
  have hd : ‖slots e p t - guideSlots e p t‖ ≺ pulse.σ := by
    simpa only [jnorm_zero] using ((g.pose p hp).reg.slot t 0).2
  have hs : ‖slots e p t - (show0 e).slots t‖ ≲ pulse.σ :=
    (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))).trans
      (hd.bound.add hw)
  exact (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_fst_le (slots e p t - (show0 e).slots t)))).trans hs

end

/-! ## Combining through the canonical round -/

variable [Piano] [Fill.Rim] [Fill.Data] [Next.West]

/-- The projected stage after canonicalization. -/
structure Screening (e : Cal.Env) (f : Rush e) : Prop extends Preview e where
  west : Next.West.Good e
  piano : Piano.Good e
  stock : Stock e (Fill.rim e)
  projected : Projected (Fill.rim e) 5.4 (footage (Piano.arc e)) (leader e) f
  slot_est {p : Hy (Cue e)} (hp : Disk 5.4 p) (t : Hy ℝ) :
    ‖(((Piano.arc e).fn p).slots t).frame - (show0 e).frame t‖ ≲ pulse.σ

class ScreeningAPI [Requested] : Prop where
  screen {e : Cal.Env} : Requested.valid e → ∃ f, Screening e f

section
variable [Plan] [Mount] [Aperture.Data] [Wrap.Data]

structure Projector (e : Cal.Env) : Prop extends Preview e where
  west : Next.West.Good e
  piano : Piano.Good e
  loaded : Spool e (Plan.mold e) (Fill.rim e) (Aperture.view e) (Aperture.band e) (Fill.arc e)
  images : snaps e

namespace Projector

variable (h : Projector e) {p : Hy (Cue e)} {x : Hy (V 4)}
include h

lemma projectible : Projectible 5.4 (footage (Piano.arc e)) where
  sound hp := footage_sound h.piano.house.toRound hp (by unfold depth Turf.xt Turf.sound; upar at h.play.valid.tower)
  per hp := (h.piano.house.time _ hp).mono fun h => periodic_iff.mp h.u

lemma ki {x} (hx : x ∈ lab e (Fill.rim e)) : sp x ∈ Ha.ki :=
  (h.loaded.small _ (le_of_lt (Stock.core_lab hx))).le.trans (by norm_num)

lemma transfer (hp : Disk 5.4 p) (hx : Ev (x ∈ lab e (Fill.rim e))) :
    Hushed (depth e) (footage (Piano.arc e) - leader e - (footage (Fill.arc e) - leader e)) p x := by
  simp only [sub_sub_sub_cancel_right]
  constructor
  · have sound := footage_sound h.loaded.grown.round (hp.mono (by norm_num : (5.4 : ℝ) ≤ 6))
      (by unfold depth Turf.xt Turf.sound; upar at h.play.valid.tower)
    exact ((h.projectible.sound hp).and sound).mono fun h => LocalJet.minus (h.1 x) (h.2 x)
  · apply Lull.zero.congr
    filter_upwards [h.piano.fn _ hp, h.west.echo.fn _ hp, hx] with i he hw hx
    filter_upwards [h.loaded.open_lab.mem_nhds hx] with y hy
    exact sub_eq_zero.mpr ((he.u (h.ki hy)).trans (hw.u hy.1))
  · intro v hv
    apply Lull.zero.congr
    filter_upwards [h.piano.vel _ hp v hv, h.west.echo.grad _ hp (.tangent v) hv, hx] with i he hw hx
    filter_upwards [h.loaded.open_lab.mem_nhds hx] with y hy
    exact sub_eq_zero.mpr ((he.u (h.ki hy)).trans (hw.u hy.1))

lemma slot_est (hp : Disk 5.4 p) (t : Hy ℝ) :
    ‖(((Piano.arc e).fn p).slots t).frame - (show0 e).frame t‖ ≲ pulse.σ := by
  obtain ⟨k, t₀, ht⟩ := adjustTime h.pos t
  have hp' := hp.mono (by norm_num : (5.4 : ℝ) ≤ 6)
  refine (Bound.of_ev_eq ?_).trans (h.slot h.images hp' ht)
  filter_upwards [h.piano.house.time _ hp, h.piano.fn _ hp, h.west.echo.fn _ hp,
    (h.loaded.grown.extension p hp').same] with i per he hw hm
  rw [h.per_frame.int_mul, ← per.slots.int_mul k t, he.slots, hw.slots, hm.slots]
  rfl

theorem screen [Cal.HeaderFace] [Frame.ReadingAPI] [Hb.DAGAPI] [MoldAPI] :
    ∃ f, Screening e f := by
  obtain ⟨f, hf⟩ := h.loaded.split (h.negative h.images)
  refine ⟨f, h.toPreview, h.west, h.piano, h.loaded.toStock, ?_, h.slot_est⟩
  refine ⟨h.projectible, h.loaded.filter_ok h.toFloorPlan, ?_, h.leader_projectible _, ?_, ?_⟩
  · rintro x (hx|hx)
    · exact h.keyhole_green hx
    · exact h.keyhole_of (h.reserve_gap hx)
  · exact Screened.replace hf le_rfl Subset.rfl (by norm_num)
      (fun _ hp _ hx => h.transfer hp hx)
  · filter_upwards [h.piano.origin] with i hi
    rw [h.leader_eq]
    change ((Piano.arc e).fn 0).u.uncurry = (show0 e).u.uncurry + pulse.σ • columns e 0
    rw [hi, h.base_u, map_zero, smul_zero, add_zero]

end Projector

/-! ## Acquisition -/

variable [Requested] [Stab.Stage] [Tracks] [Fill.Aux]
  [RenderBaseAPI] [StoryAPI] [LatchAPI] [Briefing] [Album.Media] [Album.Disc]
  [Plan.API] [Layout.Wedges] [Wrap.API] [Fill.API] [Next.West.API] [Piano.API]
  [Cal.HeaderFace] [Frame.ReadingAPI] [Hb.DAGAPI] [Hb.EndAPI] [MoldAPI]

open SmoothBranching.Gauge Branching.Ground SmoothBranching.Ground in
theorem makeScreeningAPI : ScreeningAPI where
  screen {e} he := by
    have b := Briefing.brief he
    have d := (RenderBaseAPI.rendered he).bare.deck
    have img := Wrap.API.metadata he
    have smooth := (img.pose 0 (Disk.zero (by norm_num))).reg.tends_frame
    have good := Album.good he
    have h : Preview e := by
      refine ⟨b, d, good.base, contDiff_iff_contDiffAt.mpr fun _ => (smooth _).contDiffAt,
        Album.track he, fun p => ?_, fun p t => ?_⟩
      · obtain ⟨r, hp, -⟩ := (Fill.API.beam he p (.const _)).field
        obtain ⟨i, hp⟩ := hp.exists
        change (ofNorm.cube _ univ).ball (columns e p) _ at hp
        rw [← contDiffOn_univ]
        exact cube_contDiffOn (cube_of_le hp (by unfold depth Turf.xt; upar at d.duet.play.valid.tower)) isOpen_univ
      · obtain ⟨_, hp⟩ := (good.real p (.const _)).loop.exists
        have he := congrArg (fun s => s.body.u t) hp.2.1
        simp only [Song.body_shift, Body.u_shift, Int.cast_one, one_mul] at he
        exact he
    have m := Plan.good he
    have fill := Fill.grown he
    have stock : Stock e (Fill.rim e) := by
      refine ⟨h.pos, h.play.valid, fill.built, fill.small, h.cd_distance, fun x => ?_⟩
      rw [← tx_sp x, tick, ← tx_echo, distance, distance, sp_tx, sp_tx, tx_zero, tx_zero, h.period_red]
    apply Projector.screen
    exact ⟨h, Next.West.good he, Piano.good he,
      ⟨⟨stock, m.built, fill.refines, Layout.Wedges.license he, m.rad⟩,
        fill, h.sound⟩, img⟩

end

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Optics.makeScreeningAPI

/-!
# Reading through the viewfinder

We deduce estimates and the laws of the readout from screening. We organize
these also to apply after advancing between campaign stages: after restrictions
and correction.
-/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra
open Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.EAlg SmoothBranching.EAlg Port.Control Port.Control.Base
open Album.Base (zero beam venue)
open scoped Topology ContDiff SmoothBranching.FastInstances

open Branching.Stab.MR SmoothBranching.Stab.MR
open Booth (cmd)

section
variable [Keys] {e : Cal.Env}

/-- The air arc, in chamber field notation. -/
structure AirRoll (e : Cal.Env) where
  fn : Hy (Cue e → WireField)
  vel : Hy (Cue e → Cue e → WireField)

def AirRoll.reel (a : AirRoll e) : Rush e :=
  recording a.fn a.vel

def airRoll (f : Rush e) : AirRoll e where
  fn p := Ground.curry (f.1 p)
  vel p v := Ground.curry (f.2 p v)

lemma air_reel (f : Rush e) : @AirRoll.reel _ _ (airRoll f) = @f := by
  funext i
  dsimp [AirRoll.reel, recording, airRoll]
  simp only [Ground.uncurry_curry]

/-- The aperture where we take the actual field *and* velocity through to
the monitoring arc (`a`). -/
def window (arc : Arc e (Band e.θ)) (a : AirRoll e) (p : Hy (Cue e)) : Hy (Set (V 4)) :=
  aperture (footage arc) a.reel p

def shot (arc : Arc e (Band e.θ)) (p : Hy (Cue e)) [Base] : Hy (Take e.θ) :=
  (arc.fn p).take (show0 e).toTake

lemma Projectible.jet [Base] {r : ℝ}
    {u : Hy (Cue e → WireField)} {du : Hy (Cue e → Cue e → WireField)}
    (h : Projectible r (recording u du)) :
    Ev (FieldJet (depth e) univ (P e) (Metric.ball 0 r) u du) := by
  have all : Ev (∀ p, ‖p‖ < r →
      (∀ x, Sound (depth e) (recording u du) p x) ∧
        Function.Periodic (u p).uncurry (tick e) ∧
        ∀ v, Function.Periodic (du p v).uncurry (tick e)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp => (h.sound hp).and ((h.per hp).and (h.per_vel hp))
  exact all.mono fun h => ⟨fun hp _ => (h _ (by simpa using hp)).1 _,
    fun hp => periodic_iff.mpr (h _ (by simpa using hp)).2.1,
    fun hp v => periodic_iff.mpr ((h _ (by simpa using hp)).2.2 v)⟩

end

variable [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Base] [Layout] [Layout.Suit]
    [Booth] [Keys] [Keys.Index] [Album.Base]
variable {e : Cal.Env}

/-- An aligned arc with a frame slip estimate. -/
structure Front (e : Cal.Env) (r : ℝ) (arc : Arc e (Band e.θ)) : Prop extends Preview e where
  slot {p : Hy (Cue e)} (hp : Disk r p) (t : Hy ℝ) :
    ‖(shot arc p).frame t - (show0 e).frame t‖ ≲ pulse.σ
  align {p : Hy (Cue e)} (hp : Disk r p) :
    Ev (Frame.Aligned (P e) (shot arc p).I (show0 e).rates (shot arc p).frame)

/-- Comparison air stage at current campaign disk, relative to
an input tilt (`t`) from changes of parameters. -/
structure Viewfinder (e : Cal.Env) (r : ℝ) (t : Tilt e) (arc : Arc e (Band e.θ))
    (a : AirRoll e) : Prop extends Front e r arc where
  input : t.Good r 5.4
  playfield : Projectible r (footage arc)
  sky : Projectible r a.reel
  sleeve {p : Hy (Cue e)} (hp : Disk r p) :
    Sleeve e (window arc a p)
  hushed {p : Hy (Cue e)} (hp : Disk r p) (x : Hy (V 4)) :
    Hushed (depth e) (a.reel - preview t (leader e)) p x
  zero_field : Ev ((arc.fn 0).u = (show0 e).u)
  zero_air : Ev (a.fn 0 = (show0 e).u)

variable {r : ℝ} {t : Tilt e} {arc : Arc e (Band e.θ)} {a : AirRoll e}

lemma Front.viewfinder {N : Mold} {f : Rush e}
    (h : Front e r arc) (ht : t.Good r 5.4)
    (hp : Projected N r (footage arc) (preview t (leader e)) f) :
    ∃ a, Viewfinder e r t arc a := by
  have hz : Ev ((preview t (leader e)).1 0 = (show0 e).u.uncurry) := by
    rw [h.leader_eq]
    filter_upwards [ht.origin] with i ho
    change (show0 e).u.uncurry + pulse.σ • columns e (t.fn 0) = _
    rw [ho, map_zero, smul_zero, add_zero]
  refine ⟨airRoll (air N (footage arc) (preview t (leader e)) f),
    h, ht, hp.toProjectible, air_reel _ ▸ hp.projectible,
    fun hx => by unfold window; rw [air_reel]; exact hp.sleeve hx,
    fun hx _ => by rw [air_reel]; exact hp.hushed hx _, ?_, ?_⟩
  · filter_upwards [hp.origin, hz] with i ho hz
    rw [← Ground.curry_uncurry (arc.fn 0).u]
    rw [show (arc.fn 0).u.uncurry = _ from ho.trans hz, Ground.curry_uncurry]
  · filter_upwards [hp.air_origin, hz] with i ho hz
    simpa [airRoll] using congrArg Ground.curry (ho.trans hz)

lemma Screening.window [Piano] [Fill.Rim] [Fill.Data] [Next.West] [TipMakeAPI]
    {f} (h : Screening e f) :
    ∃ a, Viewfinder e 5.4 Tilt.id (Piano.arc e) a := by
  refine Front.viewfinder ⟨h.toPreview, h.slot_est, ?_⟩ (.id le_rfl) h.projected
  intro p hp
  have hc := h.piano.house.chair _ hp
  filter_upwards [hc.law, hc.reg, h.piano.house.time _ hp] with i hl hr ht
  exact (Take.align (τ := shot (Piano.arc e) p) h.play.valid h.pos ⟨h.play.periodic.s, ht.u, ht.slots⟩ hr hl).1

namespace Viewfinder

variable (h : Viewfinder e r t arc a)
include h

lemma air_jet : Ev (FieldJet (depth e) univ (P e) (Metric.ball 0 r) a.fn a.vel) :=
  h.sky.jet

lemma field_jet : Ev (FieldJet (depth e) univ (P e) (Metric.ball 0 r)
    (fun p => (arc.fn p).u) (fun p v => (arc.vel p v).u)) :=
  h.playfield.jet

variable {p : Hy (Cue e)} (hp : Disk r p)
include hp

lemma approach :
    Approach (depth e) univ uf (fun _ => a.fn p) (show0 e).u := by
  intro x _
  refine read_val h.base_cd.contDiffAt (fun p => (h.columns_cd p).contDiffAt)
    ?_ (Disk.bound (h.input.lt _ hp))
  intro y _
  have hush := h.hushed hp y
  rw [h.leader_eq] at hush
  exact hush.val

lemma velocity {v : Hy (Cue e)} {v₀ : Cue e}
    (hv : ‖v‖ ≲ 1) (hv' : Near (𝓝 v₀) (t.vel p v)) :
    Approach (depth e) univ uf (fun _ => pulse.σ⁻¹ • a.vel p v) (beam e v₀).band.u := by
  intro x _
  refine read_vel (fun p => (h.columns_cd p).contDiffAt) ?_ hv'
  intro y _
  have hush := h.hushed hp y
  rw [h.leader_eq] at hush
  exact hush.vel hv

omit [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Layout] [Layout.Suit] [Booth] [Keys.Index] [Album.Base] h hp in
lemma transmit [UIdx] {x} (hx : x ∈ window arc a p) :
    (a.fn p).uncurry x = (shot arc p).u.uncurry x ∧
      ∀ v, (a.vel p v).uncurry x = (arc.vel p v).u.uncurry x :=
  let H := interior_subset hx.2
  ⟨H.1.symm, fun v => (H.2 v).symm⟩

lemma margin {x} (hm : x ∈ (cmd e).rack.keep) :
    ∀ᶠ z : UIdx × V 4 in uf ×ˢ 𝓝 x, z.2 ∈ @window _ _ arc a p z.1 :=
  (h.sleeve hp).margin h.toFloorPlan (subset_closure (h.rack hm))

lemma heard :
    Approach (depth e) (cmd e).rack.keep uf (fun _ => (shot arc p).u) (show0 e).u :=
  fun _ hm => (h.approach hp _ trivial).congr
    ((h.margin hp hm).mono fun ⟨_, _⟩ hx => (transmit hx).1) .rfl

lemma echo {v : Hy (Cue e)} {v₀ : Cue e}
    (hv : ‖v‖ ≲ 1) (hv' : Near (𝓝 v₀) (t.vel p v)) :
    Approach (depth e) (cmd e).rack.keep uf
      (fun _ => pulse.σ⁻¹ • (arc.vel p v).u) (beam e v₀).band.u :=
  fun _ hm => (h.velocity hp hv hv' _ trivial).congr
    ((h.margin hp hm).mono fun ⟨_, _⟩ hx => congrArg (pulse.σ⁻¹ • ·) ((transmit hx).2 _)) .rfl

end Viewfinder

/-! ## Application: detuning siren -/

namespace Preview

variable (h : Preview e)
include h

lemma job_P : (cmd e).job.P = P e := by rw [h.job_eq]; rfl

lemma loss_le_depth : 1 + (cmd e).job.loss ≤ depth e := by
  rw [h.loss_allowance]; unfold depth Turf.xt
  upar at h.play.valid.tower

lemma hundred : 100 ≤ depth e := by unfold depth Turf.xt; upar at h.play.valid.tower

lemma high : e.θ.L ≤ depth e := by unfold depth Turf.xt; upar at h.play.valid.tower

variable [KeyAPI]

lemma stereo : Stereo e ⟨show0 e, cmd e⟩ ∧ Stereo.Zero e ⟨show0 e, cmd e⟩ :=
  KeyAPI.stereo h.toStory h.marks h.keyed h.play.aligned.periodic_g

lemma locked : Locked (cmd e).job (cmd e).kit keyhole (show0 e).u (cmd e).knobs (baseSite e).program := by
  have hc : Clean (1+(cmd e).job.loss) univ (show0 e).u :=
    fun _ _ => h.base_cd.contDiffAt.of_le (by exact_mod_cast h.loss_le_depth)
  refine ⟨⟨h.keyed.works.of_le ?_, ?_, h.job_P.symm ▸ h.play.period, hc.mono (subset_univ _),
    fun _ hx => (h.toStory.cover.metricI _ (interior_subset hx)).1.sliced⟩,
    h.stereo.2.mounted, hc⟩
  · upar at h.play.valid.tower
  · rw [← h.keyed.slip]
    exact h.stereo.1.accepts

lemma licensed : Licensed (cmd e).rack (show0 e).u := h.locked.licensed

end Preview

section
variable [KeyAPI] [Piano] (h : Viewfinder e 5.4 Tilt.id (Piano.arc e) a)
include h

lemma Viewfinder.hearing {p : Hy (Cue e)} (hp : Disk 5.4 p) : Hearing e p where
  approach := (h.heard hp).of_le h.high
  licensed := h.licensed.persists ((h.heard hp).of_le h.hundred)
  velocity hv := (h.echo hp (near_norm_le hv) hv).of_le h.high

lemma Viewfinder.siren : Siren (e := e) 5.3 (fun p => p.2.1) (hum e) (dhum e) := by
  refine Tone.chorus fun i => ?_
  have le : (5.3 : ℝ) ≤ 5.4 := by norm_num
  let j := Keys.dkey e i
  refine Dial.tone (d := detDial (cmd e).rack j)
    (u := fun p => ((Piano.arc e).fn p).u) (du := fun p v => ((Piano.arc e).vel p v).u)
    (z := 0) (dz := 0) (g := (show0 e).u) (k := 0)
    ?_ (.of_forall keyJets_empty) ?_ ?_ ?_
  · exact h.field_jet.mono fun hc =>
      hc.no_period.weaken h.hundred (subset_univ _) (Metric.ball_subset_ball le)
  · filter_upwards [h.zero_field] with i hz
    rw [hz]
    exact congrFun h.locked.read_zero j
  · exact fun _ hp => moving_det h.licensed ((h.heard (Disk.mono hp le)).of_le h.hundred) j
  · intro p v hp hv

    obtain ⟨v₀, hn⟩ := near_of_bound hv
    refine ⟨_, 0, zero_period _, (h.echo (Disk.mono hp le) hv hn).of_le h.hundred,
      fun _ ha => ha.elim, ?_⟩
    change Near (𝓝 ((show0 e).dtune (cmd e).rack _ (Keys.dkey e i))) _
    rw [h.track.d]
    exact hn.snd.fst.map_nhds (continuous_apply _).continuousAt

end

theorem makeSirenAPI [KeyAPI] [Piano] [Fill.Rim] [Fill.Data] [Next.West] [TipMakeAPI]
    [Requested] [ScreeningAPI] : SirenAPI where
  hearing he _ hp :=
    let ⟨_, hs⟩ := ScreeningAPI.screen he
    let ⟨_, h⟩ := hs.window
    h.hearing hp
  siren he :=
    let ⟨_, hs⟩ := ScreeningAPI.screen he
    let ⟨_, h⟩ := hs.window
    h.siren

/-! ## Application: moving tip -/

namespace Front

variable (h : Front e r arc) {p : Hy (Cue e)} (hp : Disk r p)
include h hp

lemma frame_slip (y : Hy ℝ) :
    ‖(shot arc p).frame y - (show0 e).frame y‖ ≺₀ 1 := by
  ugrow [h.slot hp y, σ_small]

lemma tracks (y : Hy ℝ) {b} (hb : Near (𝓝 b) ((show0 e).frame y)) :
    Near (𝓝 b) ((shot arc p).frame y) :=
  hb.trans_dist (near_zero_iff.mpr (by simp only [dist_eq_norm']; ugrow [h.slot hp y, σ_small]))

lemma frame_near {y : Hy ℝ} {y₀} (hy : Near (𝓝 y₀) y) :
    Near (𝓝 ((show0 e).frame y₀)) ((shot arc p).frame y) :=
  h.tracks hp _ (h.toPreview.frame_near hy)

lemma ray (y : Hy ℝ) :
    ‖((shot arc p).frame y).ray - ((show0 e).frame y).ray‖ ≲ pulse.σ := by
  obtain ⟨v, hv⟩ := h.frame_finite y
  exact (lip (Frame.Slot.cd_ray contDiffAt_id (h.ok_frame v)) (h.tracks hp _ hv) hv).trans (h.slot hp y)

lemma normalized (y : Hy ℝ) :
    ‖Bichar.normed ((shot arc p).frame y).ray - Bichar.normed ((show0 e).frame y).ray‖ ≲ pulse.σ := by
  obtain ⟨v, hv⟩ := h.frame_finite y
  have cd := Frame.Slot.cd_ray (k := 1) contDiffAt_id (h.ok_frame v)
  exact (lip (Bichar.cd_normed ((h.ok_frame v).normal_ne 0))
    ((h.tracks hp y hv).map_nhds cd.continuousAt)
    (hv.map_nhds cd.continuousAt)).trans (h.ray hp y)

lemma seam_close :
    ‖Frame.seam (shot arc p).frame - Frame.seam (show0 e).frame‖ ≺₀ 1 := by
  unfold Frame.seam
  ugrow [h.normalized hp 0, σ_small]

lemma norms_close :
    ‖((shot arc p).frame 0).norms - ((show0 e).frame 0).norms‖ ≺₀ 1 := by
  have hc := lip Frame.Slot.contDiff_norms.contDiffAt (h.tracks hp 0 (.const _)) (.const _)
  ugrow [hc, h.slot hp 0, σ_small]

lemma tip_near {y : Hy ℝ} {y₀} (hy : Near (𝓝 y₀) y) :
    Near (𝓝 ((show0 e).tip.tip y₀)) ((shot arc p).tip.tip y) :=
  nearTX hy ((h.frame_near hp hy).map_nhds
    (Frame.Slot.cd_X (k := 0) contDiffAt_id contDiffAt_const).continuousAt)

variable [Cal.HeaderFace] [Frame.ReadingAPI]

lemma near_line (y : Hy ℝ) :
    ‖((shot arc p).frame y).X 0 - (red e y).1‖ ≲ pulse.σ := by
  simp only [← h.red_at]
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le _))).trans (h.ray hp y)

lemma beam_path {U : Hy (Set (V 4))} [Hb.DAGAPI] [Hb.EndAPI]
    (s : Sleeve e U) (y : Hy ℝ) (x : Hy (V 3))
    (hx : ‖tx y x - ((shot arc p).frame y).pt y‖ ≺₀[pulse.poly] 1) :
    Ev (tx y x ∈ U) := by
  have hm : Ev (‖x-((shot arc p).frame y).X 0‖ ≤
      ‖tx y x - ((shot arc p).frame y).pt y‖) :=
    .of_forall (by
      intro; simpa only [Frame.Slot.pt, sp_sub, sp_tx]
        using norm_sp_le (tx y x - ((shot arc p).frame y).pt y))
  have hd : Ev (‖x-(red e y).1‖ ≤ _) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub _ (((shot arc p).frame y).X 0) _)
  have ht : Ev (‖x-(red e y).1‖ < pulse.a) := by
    ugrow [hx, pulse.a_pos, pulse.a_poly, hm, hd, h.near_line hp y, σ_a]

  exact ((s.tube h.toFloorPlan).and ht).mono fun h => h.1 _ _ h.2

end Front

variable [Cal.HeaderFace] [Frame.ReadingAPI] [Hb.DAGAPI] [Hb.EndAPI]

namespace Viewfinder
open SmoothBranching.Ultra.Extensions

variable (h : Viewfinder e r t arc a) {p : Hy (Cue e)} (hp : Disk r p)
include h hp

lemma aim :
    Frame.Aim pulse.poly (P e) (depth e)
      (show0 e).u (show0 e).rates (show0 e).frame
      (shot arc p).u (shot arc p).rates (shot arc p).frame where
  period := h.play.period
  aligned := h.play.aligned
  period_c := (h.playfield.per hp).mono fun h => periodic_iff.mpr h
  aligned_c := h.align hp
  seam := h.seam_close hp
  norms := h.norms_close hp
  air := ⟨a.fn p, (h.sky.per hp).mono fun h => periodic_iff.mpr h,
    fun _ _ => h.approach hp _ trivial,
    fun y x _ hx => (h.beam_path hp (h.sleeve hp) _ _ hx).mono fun hx => by
      simpa using (transmit hx).1⟩

lemma tip_window (y : Hy ℝ) : Ev ((shot arc p).tip.tip y ∈ window arc a p) :=
  h.beam_path hp (h.sleeve hp) y _ (by simp [Frame.Slot.pt, Take.frame]; ugrow [])

lemma j1_near {y : Hy ℝ} {y₀} (hy : Near (𝓝 y₀) y) :
    Near (𝓝 ((show0 e).u.j1.uncurry ((show0 e).tip.tip y₀)))
      ((shot arc p).u.j1.uncurry ((shot arc p).tip.tip y)) := by
  simp only [Ground.uncurry_j1]
  have hc := h.approach hp ((show0 e).tip.tip y₀) trivial
  have hd := hc.fderiv_right (m := 0) (by
    rw [zero_add]
    exact_mod_cast show 1 ≤ depth e from le_trans (by decide) h.hundred)
  have ht := h.tip_near hp hy
  have hj : Near (𝓝 (WJ.j1 _ _))
      (WJ.j1 (a.fn p).uncurry ((shot arc p).tip.tip y)) :=
    (hc.tendsto_apply ht.tendsto).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => ((ContinuousLinearMap.apply ℝ _ (Pi.single i 1)).continuous.tendsto _).comp
        (hd.tendsto_apply ht.tendsto))
  refine hj.congr ?_
  filter_upwards [h.tip_window hp y, (h.sleeve hp).isOpen] with i ht ho
  exact WJ.j1_congr ((ho.eventually_mem ht).mono fun _ hx => (transmit hx).1)

lemma close : (show0 e).CloseTip (shot arc p) where
  setup := ⟨3, le_rfl, Ha.Setup.Approx.refl⟩
  period := .of_forall rfl
  damp := .of_forall rfl
  cut := .of_forall rfl
  rates := by
    change ‖(show0 e).rates - (show0 e).rates‖ ≺₀ 1
    simp; exact .zero
  frame y _ := h.frame_slip hp y
  j1 y hy := by
    obtain ⟨y₀, _, ht⟩ := isCompact_Icc.exists_near hy
    have hz : Near (𝓝 ((show0 e).tip.tip y₀)) ((show0 e).tip.tip y) :=
      nearTX ht ((h.toPreview.frame_near ht).map_nhds
        (Frame.Slot.cd_X (k := 0) contDiffAt_id contDiffAt_const).continuousAt)
    have hw : ContinuousAt (show0 e).u.j1.uncurry ((show0 e).tip.tip y₀) := by
      rw [Ground.uncurry_j1]
      exact (WJ.j1_cd h.base_cd.contDiffAt
        (show 0 + 1 ≤ _ by rw [zero_add]; exact_mod_cast le_trans (by decide) h.hundred)).continuousAt
    have hd := ((h.j1_near hp ht).sub (hz.map_nhds hw)).norm
    rw [sub_self, norm_zero] at hd
    ugrow [near_zero_iff.mp hd]

end Viewfinder

theorem makePeriscopeAPI [Piano] [Fill.Rim] [Fill.Data] [Next.West] [TipMakeAPI]
    [Requested] [ScreeningAPI] : PeriscopeAPI where
  slot he _ hp :=
    let ⟨_, hs⟩ := ScreeningAPI.screen he
    hs.slot_est hp
  close he _ hp :=
    let ⟨_, hs⟩ := ScreeningAPI.screen he
    let ⟨_, h⟩ := hs.window
    h.close hp
  aim he _ hp :=
    let ⟨_, hs⟩ := ScreeningAPI.screen he
    let ⟨_, h⟩ := hs.window
    h.aim hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Optics.makeSirenAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Optics.makePeriscopeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
