module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail.Vessel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail

open scoped Names

open_stabilization_methods

/-!
# From the filled cap to the exterior

The geometry for applying West. We run `StageAPI` starting
with a WKB packet on a collar close to (and post) the horizon.
This file: where on this collar we can use the wedge description
of the outgoing rays, and how the moving barriers and profile
coordinates fit with the fixed beam. Also: high estimates and
clearance for the fields entering the continuation.

* `Admiral`: our context for West (inventory of campaign data)
* `shelf`: outer region, including the apron. Away from
  interactions, source and feedback.
* `window`: part of the apron in the refined wedge, depending
  on path parameter. We can use exterior metadata here. It
  contains the entire beam mask on that apron (ρ below eight),
  not just the central rays.
* `cargo`: input field arc, before trimming.

Cf. Hn. We build a *single* WKB representative on the input
collar, even though we have many exterior lanes. `Ray.Jacket` is
crucial for this (the phases form a single patchwork on an open
set of disjoint rays). The transversality between the beams and
the barrier problem is also crucial: where Fill had genuinely to
add new field data here there are no outgoing beams.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow

open Filter Deck

theorem drift {X : Type} [NormedAddCommGroup X] {U : Set X} {w : X} {f : X → ℝ}
    (hf : Folds U w) (hp : Function.Periodic f w) (hc : ∀ x ∈ U, ContinuousAt f x)
    {x y : Hy X} (hx : Ev (x ∈ U)) (hy : Near (𝓝 0) (y-x)) {ε : ℝ} (he : 0 < ε) :
    Ev (|f y - f x| < ε) := by
  obtain ⟨K,hk,hku,h⟩ := hf
  obtain ⟨m, hm⟩ := ev_exists.mp (hx.mono (h _))
  obtain ⟨z,hz,hxz⟩ := hk.exists_near hm
  have hyz : Near (𝓝 z) (y + m • w) := by
    simpa only [zero_add, ← add_assoc, sub_add_cancel] using hy.add hxz
  have hcz := hc _ (hku hz)
  have h' : Near (𝓝 0) (f y - f x) := by
    simpa only [sub_self, show ∀ u (k : ℤ), f (u+k • w) = f u from fun _ k => hp.zsmul k _] using
      (hyz.map hcz).sub (hxz.map hcz)
  exact h'.ev ((continuous_abs.continuousAt).eventually
    (gt_mem_nhds (by simpa using he)))

open Ray.Layout
open Port.Control.Base (show0)
open Wizard Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

/-! ## Helpers for flight conditions -/

section

theorem jets_eval {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {S : Set P} {f : P → State} {g : P → P → State}
    (j : Jets (Iso n univ) S f g) (x : Sp) :
    Jets .ofNorm S (fun p => (f p).uncurry x) (fun p v => (g p v).uncurry x) :=
  let L : State →ₗ[ℝ] Ten ℝ := ⟨⟨fun y => y.uncurry x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  j.map_gauge L zero_lt_one fun h => by
    rw [mul_one]
    exact Iso_eval h (mem_univ (x 0)) (sp x)

theorem echo_at {d : Deck} {f g : State} (h : ∀ t, f (t+d.P) = g t) (x : Sp) :
    f.uncurry (x+d.jump) = g.uncurry x := by
  rw [uncurry_apply, sp_jump]
  exact congrFun (h _) _

variable [Keys] {e : Cal.Env}

theorem modest_lance {n} {a : Arc e TenField} {p : Hy (Cue e)} {x : Hy Sp}
    (h : ∀ s : Sting e, s.Good → Modest n (a.grad p s) x)
    {s : Lance e} (hs : s.Fair) : Modest n (hit a p s) x := by
  cases s with
  | tangent v => exact h (.tangent v) hs
  | nil z i w =>
    have hs' : w.re ≲ ‖w‖ := .of_abs_le (.of_forall
      ((Complex.abs_re_le_norm _).trans (le_abs_self _)))
    have hs'' : w.im ≲ ‖w‖ := .of_abs_le (.of_forall
      ((Complex.abs_im_le_norm _).trans (le_abs_self _)))
    have eq [UIdx] : hit a p (.nil z i w) =
        w.re • a.grad p (.nil z i false) - w.im • a.grad p (.nil z i true) :=
      Cx.formula _ _
    simp only [eq]
    exact (((h (.nil z i false) hs.1).const_smul (pulse.poly.of_bound (hs'.trans hs.2))).sub
      ((h (.nil z i true) hs.1).const_smul (pulse.poly.of_bound (hs''.trans hs.2)))).mono
      (by ugrow [])

theorem smaller {r r' : ℝ} {p : Hy (Cue e)} (hr : r' ≤ r) (hp : CueIn r' p) :
    CueIn r p := hp.mono (fun h => h.trans_le hr)

theorem Flight.trim {k k' : ℕ} {U U' : Set Sp} {z : Sp} {t} {r r'} {a : Arc e TenField}
    (h : Flight k U z t r a) (hk : k' ≤ k) (hu : U' ⊆ U) (hr : r' ≤ r) :
    Flight k' U' z t r' a where
  fn _ hp _ hx := (h.fn _ (smaller hr hp) _ (hx.mono fun h => hu h)).of_le (.of_forall hk)
  lance _ hp _ hs _ hx :=
    (h.lance _ (smaller hr hp) _ hs _ (hx.mono fun h => hu h)).of_le (.of_forall hk)
  echo _ hp := (h.echo _ (smaller hr hp)).mono fun h => h.restrict hu
  twist _ hp _ hs := (h.twist _ (smaller hr hp) _ hs).mono fun h _ hx => h _ (hu hx)
  point _ hx := (h.point _ (hx.mono fun h => hu h)).mono fun h =>
    h.mono (Metric.ball_subset_ball hr)

end

/-! ## Context -/

section

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout]
  [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Fill.Data] [Cusp.Engine] [Wizard]

/-- Context for the continuation in the shrinking chamber. -/
structure Admiral (e : Cal.Env) : Prop where
  wizard : Ready e
  plan : Plan.Good e
  grown : Fill.Grown (show0 e).toTake (show0 e).ref (Plan.mold e) (Fill.rim e)
    (Aperture.view e) (Aperture.band e) (Fill.arc e)
  metadata : Wrap.Metadata e (board e) (show0 e).ref (Suit.beam e).φ
  album : (Album.Base.zero e).run (show0 e).toRun = (show0 e).toRun
  tone (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) : Fill.Tone (show0 e).toTake (Album.Base.beam e p).band
  toneNil (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Fill.Tone (show0 e).toTake (Album.Base.echo e z i w).band
  on : (show0 e).On
  off : (show0 e).k = 0
  safe : Ray.Safe (fleet e) e.farm (show0 e).site.shell (Suit.beam e) (e.θ.S / 10^15)
  license : (fleet e).License (show0 e) (Ray.Layout.ε e)
  band : Cal.IBand (show0 e).site.shell.sheet
  radius : e.farm.rho < 0.0995

theorem admiral [Requested] [Wizard.API] [Plan.API] [Fill.Aux] [Fill.API]
    [Wrap.API] [Tracks] [Album.Media] [Spot] [Optics.Threats]
    [Ray.Layout.World] [Wedges]
    [Cal.SiteCore] [Cal.SiteData] [Stage] [StoryAPI]
    [Port.Control.RenderBaseAPI] [Cal.HeaderFace]
    {e : Cal.Env} (he : Requested.valid e) : Admiral e where
  wizard := ready he
  plan := Plan.good he
  grown := Fill.grown he
  metadata := Wrap.API.metadata he
  album := (Album.good he).base
  tone := Fill.API.beam he
  toneNil := Fill.API.echo he
  on := Spot.on he
  off := Spot.off he
  safe := (Ray.Layout.World.valid he).safe
  license := Wedges.license he
  band := (Port.Control.RenderBaseAPI.rendered he).bare.good.header.front.band
  radius := (Port.Control.RenderBaseAPI.rendered he).bare.good.header.farm.rho_lt.trans
    (by norm_num)

/-- Outer region, all the way from below the apron. -/
def shelf (e : Cal.Env) : Set Sp :=
  {x | x ∈ round (west e) ∧ -1.5 ≤ (Fill.rim e).f x}

/-- Wedge part of the apron. -/
def window (e : Cal.Env) : Hy (Cue e → Set Sp) :=
  fun p => (west e).apron ∩ (Fill.rim e).D (Aperture.view e p) 2 0

/-- The input arc. -/
def cargo (e : Cal.Env) := (Fill.arc e).map (Fill.flatten.comp Band.u)

/-- Regularity for the WKB argument at the collar, including some reserve. -/
def fathom (e : Cal.Env) := fuel (West.target e.θ) + 1000

namespace Admiral
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar

variable {e : Cal.Env} (h : Admiral e)
include h

theorem shrink : Shrinking (show0 e).toRun (Fill.rim e) (Suit.beam e) (west e) (wand e) :=
  h.wizard.shrinking

theorem firm : (west e).Firm (2 * fuel (West.target e.θ)) (West.reserve e.θ) :=
  h.shrink.equipped.2

theorem period : 0 < (west e).P := zero_lt_one.trans_le h.firm.period

theorem shrinking : (west e).rate ≤ 0 := by rw [h.shrink.rate]; norm_num

theorem valid : e.θ.Valid := h.on.valid

theorem base : (Album.Base.zero e).band.u = (show0 e).u :=
  congrArg (fun s : Stab.Run e.θ => s.u) h.album

theorem built : (Fill.rim e).Built (show0 e).ref := h.grown.built

theorem jump : (west e).jump = tx (show0 e).P 0 := by
  unfold Deck.jump; rw [h.shrink.period]

theorem through_jacket : fathom e ≤ e.θ.S / 10^15 := by
  unfold fathom fuel West.target W
  upar at h.valid.tower

theorem through_away : fathom e ≤ e.θ.S / 20 :=
  h.through_jacket.trans (Nat.div_le_div_left (by decide) (by decide))

theorem through_tone : fathom e + 1 ≤ e.θ.S / 4 :=
  by
    have := h.through_away
    have hn : 0 < fathom e := by unfold fathom; omega
    omega

theorem through_sound : fathom e + 1 ≤ e.θ.sound :=
  h.through_tone.trans (by unfold Turf.sound; omega)

theorem buoys : 10^12 ≤ e.θ.B := by upar at h.valid.tower

theorem through_fill : West.reserve e.θ + 100 ≤ Fill.order e.θ := by
  have := h.buoys
  unfold Fill.order West.reserve
  omega

theorem through_west : e.θ.sound + 100 ≤ West.order e.θ := by
  have := h.buoys
  unfold Turf.sound West.order
  omega

theorem through_keep : West.order e.θ + 100 ≤ keepLevel (West.reserve e.θ) := by
  have := h.buoys
  unfold West.order keepLevel West.reserve W
  omega

/-! ## Caps and zone -/

theorem open_apron : IsOpen (west e).apron := apron_open h.firm

theorem open_zone : IsOpen (West.zone (Fill.rim e)) :=
  (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).inter
    (isOpen_lt continuous_const h.built.smooth.continuous)

theorem open_cap (v : ℝ) : IsOpen ((Fill.rim e).cap v) :=
  isOpen_lt h.built.smooth.continuous continuous_const

theorem ki_field : sp ⁻¹' ki ⊆ (west e).field :=
  fun _ hx => lt_of_le_of_lt hx h.shrink.radius.1

section
variable {x : Sp}

theorem cap_small (hx : x ∈ (Fill.rim e).cap 2) : rad (sp x) < 0.133 :=
  (h.grown.small _ (le_of_lt hx)).trans (by norm_num)

theorem low_cap (hx : x ∈ (west e).field) (hl : (west e).h x < 3) :
    (Fill.rim e).f x < 1 := by
  rw [h.shrink.height _ (field_round _ hx)] at hl
  linarith only [hl]

theorem apron_cap : (west e).apron ⊆ (Fill.rim e).cap 2 :=
  fun _ hx => lt_trans (h.low_cap hx.1 hx.2.2) (by norm_num : (1:ℝ) < 2)

theorem shadow_cap : (west e).shadow ⊆ (Fill.rim e).cap 0 := by
  rintro x ⟨hx,hl⟩
  rw [h.shrink.height _ (field_round _ hx)] at hl
  change (Fill.rim e).f x < 0
  linarith only [hl]

theorem cap_shadow : (Fill.rim e).cap 0 ⊆ (west e).shadow := by
  intro x hx
  change (Fill.rim e).f x < 0 at hx
  have hm := h.cap_small (x := x) (hx.trans (by norm_num))
  have hf := hm.trans h.shrink.radius.1
  refine ⟨hf, ?_⟩
  rw [h.shrink.height _ hf.le]
  exact mul_neg_of_pos_of_neg (by norm_num) hx

theorem reference :
    EqOn ((west e).hem • (show0 e).u.uncurry) (west e).u.uncurry
      ((west e).shadow ∪ (west e).collar) := by
  intro x hx
  refine (h.shrink.reference x (h.cap_small ?_)).symm
  rcases hx with hx|hx
  · apply lt_trans (b := (0:ℝ)) (h.shadow_cap hx) (by norm_num : (0:ℝ) < 2)
  · exact h.apron_cap (swathe _ hx)

theorem collar_zone : (west e).collar ⊆ West.zone (Fill.rim e) := by
  intro x hx
  refine ⟨h.cap_small (h.apron_cap (swathe _ hx)), ?_⟩
  have hl := hx.1.2
  rw [h.shrink.depth, h.shrink.height _ (field_round _ hx.1.1)] at hl
  linarith only [hl]

theorem zone_active : West.zone (Fill.rim e) ⊆ (west e).active := by
  rintro x ⟨hr, hl⟩
  have hf := hr.trans h.shrink.radius.1
  refine ⟨hf, ?_⟩
  rw [h.shrink.depth, h.shrink.height _ hf.le]
  linarith only [hl]

theorem base_zone :
    EqOn (west e).u.uncurry (show0 e).u.uncurry (West.zone (Fill.rim e)) := by
  intro x hx
  rw [h.shrink.reference x hx.1, hem_one (h.zone_active hx), one_smul]

/-! ## Shelf clearance -/

theorem active_shelf : (west e).active ⊆ shelf e := by
  rintro x ⟨hx, hl⟩
  have hr := field_round _ hx
  rw [h.shrink.depth, h.shrink.height _ hr] at hl
  exact ⟨hr, by linarith only [hl]⟩

theorem apron_high (hx : x ∈ (west e).apron) : -1 < (Fill.rim e).f x := by
  have hl := hx.2.1
  rw [h.shrink.depth, h.shrink.height _ (field_round _ hx.1)] at hl
  linarith only [hl]

theorem apron_shelf : (west e).apron ⊆ shelf e :=
  fun _ hx => ⟨field_round _ hx.1, le_trans (by norm_num) (h.apron_high hx).le⟩

theorem off_locus (hx : x ∈ shelf e) : x ∉ (show0 e).setup.locus := by
  intro hin
  have hl : (Fill.rim e).f x < -2 := (h.grown.locus hin).1
  exact (hl.trans_le (le_trans (by norm_num) hx.2)).false

theorem shelf_field (hx : x ∈ shelf e) : x ∈ (fleet e).field :=
  lt_of_le_of_lt hx.1 h.shrink.radius.2

theorem gap (hx : x ∈ shelf e) : 0 < (show0 e).ref.h.gap x := by
  obtain ⟨_, ha, hb⟩ := h.built.margin
  exact lt_of_not_ge fun hn => ((hb x (hn.trans ha.le)).trans_le
    (le_trans (by norm_num) hx.2)).false

theorem away_red (hx : x ∈ shelf e) : x ∉ Ray.source (show0 e).site.shell := by
  intro hw
  change sp x = _ at hw
  apply (h.gap hx).ne'
  rw [← tx_sp x, hw]
  exact h.built.ok.setting.valid.gap_pt _ ((show0 e).site.shell.src _)

theorem away_nodes (hx : x ∈ shelf e) : x ∉ (fleet e).collision := by
  intro hw
  exact (h.safe.tube (subset_closure hw)).not_gt
    (lt_trans (h.radius.trans (h.band _ _).1) (sub_pos.mp (h.gap hx)))

theorem localOK : (fleet e).LocalOK := h.safe.full.toLocalOK

theorem clear (hx : x ∈ shelf e) : x ∈ (fleet e).clear :=
  fun i k hin => h.away_nodes hx
    ⟨i, k, h.localOK.diamond_closure _ h.localOK.six_lt_maxT le_rfl hin⟩

theorem exterior (hx : x ∈ shelf e) : x ∈ (fleet e).exterior :=
  h.localOK.clear_subset (h.clear hx)

/-- Jacket bounds are available even through the apron. -/
theorem jacket : Ray.Jacket (fleet e) (west e).beam (e.θ.S / 10^15)
    (Ray.source (show0 e).site.shell) := by
  rw [h.shrink.beam]
  exact h.safe.jacket

theorem jacket_at (hx : x ∈ shelf e) :
    Ray.At (west e).beam (fleet e).g (e.θ.S / 10^15) x :=
  h.jacket.west (h.shelf_field hx) (h.exterior hx) (h.away_red hx)

end

theorem rim_per : Function.Periodic (Fill.rim e).f (west e).jump :=
  h.jump.symm ▸ h.built.periodic

theorem wobble {x y : Hy Sp} (hx : Ev (x ∈ round (west e))) (hy : Near (𝓝 0) (y-x)) :
    Ev (|(Fill.rim e).f y - (Fill.rim e).f x| < 0.5) :=
  drift (round_fold _ h.period) h.rim_per
    (fun _ _ => h.built.smooth.continuous.continuousAt) hx hy (by norm_num)

theorem folds : Folds (shelf e) (west e).jump := by
  refine .of_compact h.period (isCompact_rad_le (west e).R) (fun _ hx => hx.1)
    ((closed_round (west e)).inter
      (isClosed_le (continuous_const (y := (-1.5 : ℝ))) h.built.smooth.continuous)) ?_
  intro x
  simp only [shelf, round, mem_ofPred_eq, sp_jump, h.rim_per x]

theorem mask : JB (shelf e) (fathom e) 1 (west e).beam.ρ :=
  h.folds.bound (h.firm.west_valid h.shrinking).per_ρ fun _ hx =>
    (h.jacket_at hx).cd_ρ.of_le (by exact_mod_cast h.through_jacket)

theorem phase : JB (shelf e) (fathom e) 1 (west e).beam.φ :=
  h.folds.bound (h.firm.west_valid h.shrinking).per_φ fun _ hx =>
    (h.jacket_at hx).cd_φ.of_le (by exact_mod_cast h.through_jacket)

/-! ## Tip clearance -/

theorem ray_cap (t : ℝ) : (show0 e).tip.tip t ∈ (Fill.rim e).cap (-2) := by
  have hc := h.built.ok.setting.valid
  have eq := (hc.defect_eq_zero _ _).mp (h.built.ok.match_ray t)
  have gap0 : (show0 e).ref.h.gap ((show0 e).tip.tip t) = 0 := by
    change (show0 e).ref.h.gap (tx t (Bichar.normed ((show0 e).ref.s t).ray).1) = 0
    rw [eq]; exact hc.gap_pt ..
  obtain ⟨_, ha, hb⟩ := h.built.margin
  exact hb _ (le_trans gap0.le ha.le)

theorem near_cap {t : Hy ℝ} {x : Hy Sp}
    (hx : Near (𝓝 0) (x - (show0 e).tip.tip t)) :
    Ev (x ∈ (Fill.rim e).cap (-1.5)) := by
  have ht (t : ℝ) : (show0 e).tip.tip t ∈ round (west e) := by
    have hl : (Fill.rim e).f _ < -2 := h.ray_cap t
    exact (lt_trans (h.cap_small (hl.trans (by norm_num))) h.shrink.radius.1).le
  filter_upwards [h.wobble (.of_forall (ht _)) hx] with _ hy
  have hl : (Fill.rim e).f _ < -2 := h.ray_cap t
  change (Fill.rim e).f _ < _
  linarith only [hl, (abs_lt.mp hy).2]

theorem spatial_cap {t : Hy ℝ} {x : Hy (V 3)}
    (hx : Near (𝓝 0) (x - ((show0 e).ref.s t).X 0)) :
    Ev (tx t x ∈ (Fill.rim e).cap (-1.5)) := by
  apply h.near_cap (t := t)
  change Near _ (tx t x - tx t (((show0 e).ref.s t).X 0))
  simpa only [← tx_sub, sub_self, tx_zero_zero] using
    hx.map ((continuous_const (y := (0:ℝ))).tx continuous_id').continuousAt

theorem off_ray {x : Hy Sp} (hx : Ev (x ∈ shelf e)) :
    ¬ dist (sp x) ((show0 e).ref.s (x 0)).ray.1 ≺ 1 := by
  intro hn
  have ht : Ev (x ∈ (Fill.rim e).cap (-1.5)) := by
    simpa only [tx_sp] using h.spatial_cap (t := x 0) (x := sp x)
      (near_nhds_iff.mpr (by
        simpa only [Frame.Slot.ray, dist_zero_right, ← dist_eq_norm] using hn))
  exact ev_const.mp ((hx.and ht).mono (fun ⟨hx,ht⟩ => hx.2.not_gt ht))

variable {p : Hy (Cue e)}

theorem pose (hp : CueIn 6 p) :
    Wrap.Pose e (board e) (show0 e).ref (Suit.beam e).φ p :=
  h.metadata.pose p hp

/-- Tip of the current field of the incoming arc. -/
theorem tip (hp : CueIn 6 p) :
    Ev (∀ t, (((Fill.arc e).fn p).take (show0 e).toTake).tip.tip t ∈ (Fill.rim e).cap 0) := by
  refine ev_forall.mpr fun t => (h.spatial_cap ?_).mono
    (fun hv => lt_trans hv (by norm_num : (-1.5:ℝ) < 0))
  let L := (Frame.Slot.lin_X (a := e.θ.a) 0).mk' _
  have hn : Near (𝓝 0) ((((Fill.arc e).fn p).slots t).frame - (show0 e).ref.s t) := by
    have hn' : Near (𝓝 0) (Wrap.frame e p t - (show0 e).ref.s t) :=
      near_nhds_iff.mpr (by
        simp only [dist_zero_right]
        exact (h.pose hp).reg.close_slots.value t)
    refine hn'.congr ?_
    filter_upwards [(h.grown.extension p hp).same] with _ hh
    rw [hh.slots]
    rfl
  have hv := hn.map L.continuous_of_finiteDimensional.continuousAt
  simp only [map_zero, map_sub] at hv
  exact hv

variable {x : Hy Sp}

theorem weights : (board e).tag.r.Weights := h.built.core_valid.weights

theorem off_tip (hx : Ev (x ∈ shelf e)) : Wrap.OffTip e (board e) x := by
  have hb : ∀ᶠ y in 𝓝 (0 : V 3), y ∈ (Fill.rim e).box (board e).tag := by
    have hr : 0 < (Fill.rim e).R := h.built.core_valid.R.1
    have hz : 0 < (Fill.rim e).Z := by
      unfold Wedge.Mold.Z
      linarith only [h.built.hi, h.built.lo]
    exact (((continuous_apply 0).abs).continuousAt.eventually
      (ge_mem_nhds (by simpa using mul_pos hr hz))).and
      ((h.weights.continuous_rho.comp continuous_sp).continuousAt.eventually
        (ge_mem_nhds (by simpa using hr)))
  intro hn
  have ht : Near (𝓝 0) ((board e).tag.coord x) :=
    near_nhds_iff.mpr (by simpa only [dist_zero_right] using hn)
  apply ev_const.mp
  filter_upwards [hx,ht.ev hb] with _ hx hb
  exact hx.2.not_gt ((h.built.box_fits x hb).2.trans (by norm_num))

/-! ## The wedge window -/

theorem registered (hp : CueIn 6 p) (x : Hy Sp) :
    Near (𝓝 0) (Wrap.Z e p x - x) := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]
  exact (Budget.bound_base.mp ((h.pose hp).reg.backward x 0).val).trans_strict (σ_tiny pulse)

theorem move (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron)) :
    Ev (Wrap.Z e p x ∈ shelf e ∩ (Fill.rim e).cap 2) := by
  filter_upwards [hx, h.wobble (hx.mono fun hx => field_round _ hx.1) (h.registered hp x)]
    with _ hx hw
  obtain ⟨hl, hr⟩ := abs_lt.mp hw
  have hc : (Fill.rim e).f (Wrap.Z e p x) < 2 := by
    linarith only [hr, h.low_cap hx.1 hx.2.2]
  exact ⟨⟨(lt_trans (h.cap_small hc) h.shrink.radius.1).le,
    by linarith only [hl, h.apron_high hx]⟩, hc⟩

theorem mask_slip (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron)) :
    Ev (|(west e).beam.ρ (Wrap.Z e p x) - (west e).beam.ρ x| < 0.5) :=
  drift h.folds (h.firm.west_valid h.shrinking).per_ρ (fun _ hx => (h.jacket_at hx).cd_ρ.continuousAt)
    (hx.mono fun hx => h.apron_shelf hx) (h.registered hp x) (by norm_num)

/-- On the apron, exact correspondence with the reference
barrier. The new aperture coordinates have moved. -/
theorem window_iff (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron)) :
    Ev (x ∈ window e p ↔ Wrap.Z e p x ∈ (Fill.rim e).D (board e).tag 2 0) := by
  have hp' := (h.pose hp).reg
  filter_upwards [hx, h.move hp hx, hp'.coord, hp'.rates] with _ hx hz hc hr
  rw [window, mem_inter_iff, and_iff_right hx, Wedge.Mold.mem_D, Wedge.Mold.mem_D,
    and_iff_right hz.2, and_iff_right (h.apron_cap hx)]
  unfold Wedge.View.v Wedge.View.ρ
  rw [hc, hr]
  rfl

/-- The window sits jointly openly in the disk and apron. -/
theorem window_open [Wedge.MoldAPI] (hp : CueIn 6 p) (hx : Ev (x ∈ window e p)) :
    Ev (∀ᶠ y in 𝓝 (p,x), ‖y.1‖ < 6 ∧ y.2 ∈ window e y.1) := by
  have iff : Ev (∀ q, ‖q‖ < 6 → ∀ x ∈ (west e).apron,
      x ∈ window e q ↔ Wrap.Z e q x ∈ (Fill.rim e).D (board e).tag 2 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hq => ev_forall.mpr fun _ =>
      ev_imp.mpr (h.window_iff hq)
  obtain ⟨_, _, hf⟩ := h.built.fit
  have ho : IsOpen ((Fill.rim e).D (board e).tag 2 0) :=
    (hf.roomy_D (by norm_num) (by norm_num)).isOpen
  filter_upwards [hp,hx,iff,((h.pose hp).reg.backward x 0).cd] with _ hp hx hw hc
  have hc' : ContinuousAt (fun y => Wrap.Z e y.1 y.2) (p,x) := by
    simpa only [Pi.add_def, sub_add_cancel] using hc.continuousAt.add continuousAt_snd
  have hx' := (hw p hp x hx.1).mp hx
  filter_upwards [hc'.eventually (ho.mem_nhds hx'),
    continuousAt_fst.norm.eventually (gt_mem_nhds hp),
    continuousAt_snd.eventually (h.open_apron.mem_nhds hx.1)] with y hy hp hx
  exact ⟨hp, (hw _ hp _ hx).mpr hy⟩

theorem wider :
    (Fill.rim e).D (board e).tag 2 0 ⊆ (board e).D := by
  have r : (Fill.rim e).Refines (board e).M := h.grown.refines
  intro y hy
  rw [Wedge.Mold.mem_D] at hy
  rw [Board.D, Wedge.Mold.mem_D]
  refine ⟨lt_trans (r.thin (le_of_lt hy.1)) (by norm_num : (-2:ℝ) < 1), ?_⟩
  rw [← r.rad, ← r.hi, ← r.δ]
  exact fun hn => (hy.2 hn).trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (add_le_add_right (by norm_num) _) _) (h.weights.rho_nonneg _))

theorem outside (hp : CueIn 6 p) (hx : Ev (x ∈ window e p)) :
    Ev (x ∈ Wrap.outside e (board e) p) := by
  have reg := (h.pose hp).reg
  filter_upwards [hx, h.window_iff hp (hx.mono fun h => h.1), reg.domain (Wrap.Z e p x),
    reg.right] with _ hx hw hd hr
  rw [hr x] at hd
  exact ⟨hd.mpr (h.wider (hw.mp hx)), h.clear (h.apron_shelf hx.1)⟩

/-- The beam mask stays inside the window. Thus we need no
new leading-order construction in this part of the apron. -/
theorem masked (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron))
    (hb : Ev ((west e).beam.ρ x < 8)) :
    Ev (x ∈ window e p ∧ Wrap.Z e p x ∈ (board e).rays 9) := by
  have rad := h.grown.refines.rad.trans_lt h.plan.rad
  filter_upwards [h.window_iff hp hx, h.move hp hx, h.mask_slip hp hx, hb]
    with _ hw hz hm hb
  have h9 : (west e).beam.ρ (Wrap.Z e p x) < 9 := by
    linarith only [(abs_lt.mp hm).2,hb]
  have ray := (h.jacket.lt (h.shelf_field hz.1) (by norm_num)).mp h9
  have hd := (h.license.clearance (w := 0) h.built rad (by norm_num) (by norm_num)
    ⟨subset_closure ray.1,hz.2⟩).resolve_right (h.away_red hz.1)
  exact ⟨hw.mpr hd, ⟨h.wider hd, h.exterior hz.1⟩, ray⟩

theorem under_mask (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron))
    (hb : Ev ((west e).beam.ρ x < 8)) : Ev (x ∈ window e p) :=
  (h.masked hp hx hb).mono fun h => h.1

/-- Conversely the active amplitudes stay deep in the mask. -/
theorem deep (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron))
    (hz : Wrap.Here e (board e) (Wrap.Z e p x)) :
    Ev ((west e).beam.ρ x ≤ 1) := by
  have hi := (fleet e).cd_size (m := 0) |>.continuous.continuousAt
    (x := 0)
  have h0 : (fleet e).size 0 < 0.5 := by norm_num [Ray.Fleet.size]
  filter_upwards [h.mask_slip hp hx, h.move hp hx, hz.1, (hz.2.map hi).ev (gt_mem_nhds h0)]
    with _ hm hmv hl hs
  have hr := (h.jacket.lt (h.shelf_field hmv.1) (by norm_num : (0.5:ℝ) ≤ 13)).mpr ⟨hl,hs⟩
  linarith only [(abs_lt.mp hm).1, hr]

theorem general (hp : CueIn 6 p) (hx : Ev (x ∈ window e p)) :
    Wrap.General e (board e) (west e).beam.φ p x := by
  rw [h.shrink.beam]
  exact (h.pose hp).general x (h.outside hp hx)

theorem away (hp : CueIn 6 p) (hx : Ev (x ∈ window e p)) :
    Wrap.Away e (board e) (west e).beam.φ p x :=
  (h.general hp hx).away (h.off_tip (hx.mono fun hx => h.apron_shelf hx.1))

variable {z : Hy ℂ}

theorem nil_away (hp : CueIn 6 p) (hx : Ev (x ∈ window e p))
    (hz : Ev (‖z‖ = 1)) (i : OKey e) (b : Bool) :
    Wrap.NilAway e (board e) p z i x b :=
  ((h.pose hp).nil z hz i).away x (h.outside hp hx)
    (h.off_tip (hx.mono fun hx => h.apron_shelf hx.1)) b

private theorem shaped {v : Hy Carrier} (hp : CueIn 6 p)
    (hc : ∀ x : Hy Sp, Ev (x ∈ window e p) → Ev (Far.Circular (fun θ => v (x,θ))))
    (hs : ∀ x : Hy Sp, Ev (x ∈ window e p) → ∀ θ : Hy ℝ, Ev (v (x,θ) ≠ 0) →
      Wrap.Here e (board e) (Wrap.Z e p x)) :
    Ev (Next.Shape (west e).beam (window e p) v) := by
  have hall : Ev (∀ x ∈ window e p, Far.Circular (fun θ => v (x,θ)) ∧
      ∀ θ, v (x,θ) ≠ 0 → (west e).beam.ρ x ≤ 1) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (hc x hx).and
      (ev_forall.mpr fun θ => ev_imp.mpr fun hv =>
        h.deep hp (hx.mono fun h => h.1) (hs x hx θ hv))
  exact hall.mono fun ha => ⟨fun x hx => (ha x hx).1.1,
    fun x hx hb θ => by_contra fun hn => hb.not_ge ((ha x hx).2 θ hn)⟩

theorem shape (hp : CueIn 6 p) : Ev (Next.Shape (west e).beam (window e p) (Wrap.rep e p).amp) :=
  h.shaped hp (fun _ hx => (h.general hp hx).circular) (fun _ hx => (h.general hp hx).support)

theorem nil_shape (hp : CueIn 6 p) (hz : Ev (‖z‖ = 1)) (i : OKey e) (b : Bool) :
    Ev (Next.Shape (west e).beam (window e p) (Wrap.drep e p z i b).amp) :=
  let hn := (h.pose hp).nil z hz i
  h.shaped hp (fun x hx => hn.circular x b (h.outside hp hx))
    (fun x hx θ => hn.support x θ b (h.outside hp hx))

theorem outside_all (hp : CueIn 6 p) :
    Ev (window e p ⊆ Wrap.outside e (board e) p) :=
  ev_forall.mpr fun _ => ev_imp.mpr (h.outside hp)

theorem echo_rep (hp : CueIn 6 p) :
    Ev ((Wrap.rep e p).Periodic (window e p) (west e).P) := by
  rw [h.shrink.period]
  exact ((h.pose hp).shift.and (h.outside_all hp)).mono fun ⟨h,hs⟩ => h.restrict hs

theorem origin_rep :
    Ev (∀ x ∈ window e 0, (Wrap.rep e 0).g x = (show0 e).u.uncurry x ∧
      (Wrap.rep e 0).φ x = (west e).beam.φ x ∧ ∀ θ, (Wrap.rep e 0).amp (x,θ) = 0) := by
  rw [h.shrink.beam]
  exact (h.metadata.origin.and (h.outside_all (cue_zero e (by norm_num)))).mono
    fun ⟨ho,hs⟩ x hx => ho.2 x (hs hx)

/-! ## High regularity on the whole shelf -/

theorem paid (hp : CueIn 6 p) (hx : Ev (x ∈ shelf e)) :
    Modest (Fill.order e.θ) ((cargo e).fn p) x ∧
    ∀ s : Sting e, s.Good → Modest (Fill.order e.θ) ((cargo e).grad p s) x :=
  h.grown.away p hp x
    (hx.mono fun hx => le_trans hx.1 h.shrink.radius.2.le) (h.off_ray hx)

/-- The incoming field can be used as input data at high order:
the whole shelf, in particular the apron, is off the tip. -/
theorem flight : Flight (Fill.order e.θ) (shelf e) (west e).jump .west 6 (cargo e) where
  fn _ hp _ hx := (h.paid hp hx).1
  lance _ hp _ hs _ hx := modest_lance (h.paid hp hx).2 hs
  echo p hp := (h.grown.round.time p hp).mono fun ht x _ => by
    have he := ht.u
    rw [← h.shrink.period] at he
    exact echo_at he x
  twist p hp s hs := by
    cases s with
    | tangent v =>
      filter_upwards [h.grown.round.vel_time p hp v hs] with _ ht x _
      have he := ht.u
      rw [← h.shrink.period] at he
      exact echo_at he x
    | nil z i w =>
      filter_upwards [h.grown.round.twist p hp z hs.1 i] with _ ht x _
      have he := ht.u w
      rw [← h.shrink.period] at he
      exact echo_at he x
  point x _ := h.grown.round.u_jets.mono fun j => jets_eval j x

end Admiral
end

/-! ## Wire observations

Two sorts of agreement used later:

* `Quiet`: off feedback, the parameter in the equation is
  actually a setting; this lets us compare the equation, variation
  equation and linear coefficients even across different setups.
* Through an open set containing all sensors, we can reason about
  solutions which agree there, in a common setup (including through
  feedback).
-/

abbrev Setting := Sp → Reduced.Param

section

variable {x : Sp} {u v w z : State}

/-- The local equation and linearization with fixed settings. -/
def plain (p : Setting) (f : TenField) : TenField :=
  fun x => Reduced.form.resid (p x, WJ.j2 f x)

def slope (p : Setting) (f g : TenField) : TenField :=
  fun x => fderiv ℝ Reduced.form.resid (p x, WJ.j2 f x) (0, WJ.j2 g x)

def linear (p : Setting) (f : TenField) : Sp → LC SymIx ℝ :=
  fun x => Reduced.form.lin (p x, WJ.j2 f x)

theorem read_eval (D : Doctrine) (s : Scene) (u : State) (x : Sp) :
    (D.eval s u).uncurry x = D.form.resid ((D.env s u).uncurry x, WJ.j2 u.uncurry x) := by
  rw [← uncurry_j2]; rfl

theorem read_deval (D : Doctrine) (s : Scene) (u v : State) (η : Dial) (x : Sp) :
    (D.devalξ s u v η).uncurry x = fderiv ℝ D.form.resid
      ((D.env s u).uncurry x, WJ.j2 u.uncurry x)
      ((D.denvξ s u v η).uncurry x, WJ.j2 v.uncurry x) := by
  rw [← uncurry_j2, ← uncurry_j2]; rfl

theorem read_lc (D : Doctrine) (s : Scene) (u : State) (x : Sp) :
    (D.lc s u).uncurry x = D.form.lin ((D.env s u).uncurry x, WJ.j2 u.uncurry x) := by
  rw [← uncurry_j2]; rfl

structure Quiet (s : Scene) (p : Setting) (x : Sp) : Prop where
  env (D u) : (Doctrine.env D s u).uncurry x = p x
  denv (D u v η) : (Doctrine.denvξ D s u v η).uncurry x = 0

variable {s : Scene} {p : Setting}

theorem quiet (hc : sp x ∈ cube) (hoff : x ∉ s.senders)
    (he : s.envBase.uncurry x = p x) : Quiet s p x where
  env D u := (D.env_outside u hc hoff).self_of_nhds.trans he
  denv D u v η :=
    (eventually_zero_of_notMem_footprint hc
      (fun h => hoff (D.denvξ_subset s u v η h))).self_of_nhds

/-- Local reading at a field. -/
structure LocalLaw (D : Doctrine) (s : Scene) (p : Setting) (x : Sp) (u : State) : Prop where
  eval : (D.eval s u).uncurry x = plain p u.uncurry x
  lc : (D.lc s u).uncurry x = linear p u.uncurry x
  deval (v η) : (D.devalξ s u v η).uncurry x = slope p u.uncurry v.uncurry x

theorem Quiet.law (h : Quiet s p x) (u) : LocalLaw orthodox s p x u where
  eval := by rw [read_eval, h.env]; rfl
  lc := by rw [read_lc, h.env]; rfl
  deval _ _ := by rw [read_deval, h.env, h.denv]; rfl

theorem Quiet.clipped [ClipAPI] {γ : ℕ} (h : Quiet s p x)
    (hs : Safe γ (u.uncurry x)) : LocalLaw (clip γ) s p x u where
  eval := by
    rw [read_eval, h.env]
    exact (ClipAPI.resid_eq (z := (p x, WJ.j2 u.uncurry x)) hs).self_of_nhds
  lc := by
    rw [read_lc, h.env]
    exact ClipAPI.lin_eq hs
  deval _ _ := by
    rw [read_deval, h.env, h.denv,
      (ClipAPI.resid_eq (z := (p x, WJ.j2 u.uncurry x)) hs).fderiv_eq]
    rfl

variable {s' : Scene} {D D' : Doctrine}

theorem LocalLaw.eq_eval (h : LocalLaw D s p x u) (h' : LocalLaw D' s' p x v)
    (hu : u.uncurry =ᶠ[𝓝 x] v.uncurry) :
    (D.eval s u).uncurry x = (D'.eval s' v).uncurry x := by
  rw [h.eval, h'.eval, plain, plain, j2_congr hu]

theorem LocalLaw.eq_deval (h : LocalLaw D s p x u) (h' : LocalLaw D' s' p x v)
    (hu : u.uncurry =ᶠ[𝓝 x] v.uncurry) (hw : w.uncurry =ᶠ[𝓝 x] z.uncurry) {η η'} :
    (D.devalξ s u w η).uncurry x = (D'.devalξ s' v z η').uncurry x := by
  rw [h.deval, h'.deval, slope, slope, j2_congr hu, j2_congr hw]

theorem LocalLaw.eq_lc (h : LocalLaw D s p x u) (h' : LocalLaw D' s' p x v)
    (hu : u.uncurry =ᶠ[𝓝 x] v.uncurry) :
    (D.lc s u).uncurry x = (D'.lc s' v).uncurry x := by
  rw [h.lc, h'.lc, linear, linear, j2_congr hu]

/-- A region of agreement large enough to identify environments. -/
structure Hears (s : Scene) (U : Set Sp) : Prop where
  shaped : ∃ k, Ha.Shape k s
  region : IsOpen U
  sensors : s.sensors ⊆ U

theorem near_eq {X Y : Type*} [TopologicalSpace X] {f g : X → Y} {U : Set X} {x : X}
    (ho : IsOpen U) (hu : EqOn f g U) (hx : x ∈ U) : f =ᶠ[𝓝 x] g :=
  (eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun _ hy => hu hy

namespace Hears

variable {U : Set Sp} (h : Hears s U) (hu : EqOn u.uncurry v.uncurry U)
include h hu

theorem jets : EqOn u.j1.uncurry v.j1.uncurry (s.region univ) := by
  rw [uncurry_j1, uncurry_j1]
  exact fun _ hx => j1_congr (near_eq h.region hu (h.sensors hx.1))

theorem env (D) : Doctrine.env D s u = D.env s v :=
  let ⟨_, hs⟩ := h.shaped
  (eqOn_univ ..).mp (hs.env_congr .univ D (h.jets hu))

theorem denv (D) (hw : EqOn w.uncurry z.uncurry U) (η) :
    Doctrine.denvξ D s u w η = D.denvξ s v z η :=
  let ⟨_, hs⟩ := h.shaped
  (eqOn_univ ..).mp (hs.denvξ_congr .univ D (h.jets hu) (h.jets hw) (fun _ _ => rfl))

theorem eval (D) : EqOn (Doctrine.eval D s u).uncurry (D.eval s v).uncurry U := by
  intro x hx
  rw [read_eval, read_eval, h.env hu D, j2_congr (near_eq h.region hu hx)]

theorem lc (D) : EqOn (Doctrine.lc D s u).uncurry (D.lc s v).uncurry U := by
  intro x hx
  rw [read_lc, read_lc, h.env hu D, j2_congr (near_eq h.region hu hx)]

theorem deval (D) (hw : EqOn w.uncurry z.uncurry U) (η) :
    EqOn (Doctrine.devalξ D s u w η).uncurry (D.devalξ s v z η).uncurry U := by
  intro x hx
  rw [read_deval, read_deval, h.env hu D, h.denv hu D hw,
    j2_congr (near_eq h.region hu hx), j2_congr (near_eq h.region hw hx)]

end Hears

end

section
variable {d : Deck} {q b : ℕ} (hd : d.Firm q b)
include hd

theorem round_cube {x} (hx : x ∈ round d) : sp x ∈ cube :=
  mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans
    (le_trans hx (hd.radius.2.trans (by norm_num))))

theorem deck_quiet (ξ) {x} (hx : x ∈ round d) (hoff : x ∉ d.setup.locus) :
    Quiet (d.scene ξ) (d.scene 0).envBase.uncurry x :=
  quiet (round_cube hd hx) (by
    have he : (d.scene ξ).senders = d.setup.senders := Setup.shrink_senders _
    rw [he]
    exact fun h => hoff (.inr h)) rfl

theorem collar_quiet (ξ) {x} (hx : x ∈ d.collar) :
    Quiet (d.scene ξ) (d.scene 0).envBase.uncurry x :=
  deck_quiet hd ξ (field_round _ hx.1.1) (fun h => hx.2.not_ge (hd.locus h).2)

theorem sensors : d.setup.sensors ⊆ d.active := by
  intro x hx
  obtain ⟨h1,h2⟩ := hd.locus (.inl hx)
  exact ⟨h1, by linarith only [h2, hd.deep]⟩

theorem expand_hears (ξ : Dial) : Hears (d.setup.expand ξ) d.active where
  shaped :=
    let ⟨t,ht,e⟩ := hd.timed
    ⟨_, hd.smooth.expand, ⟨t,ht,e.expand⟩, hd.periodic.span_pos⟩
  region := hd.open_active
  sensors := by rw [Setup.expand_sensors]; exact sensors hd

theorem safe_value {x : Hy Sp} (hx : Ev (x ∈ closure d.active)) :
    ∃ u₀, Safe d.γ u₀ ∧ Near (𝓝 u₀) (d.u.uncurry x) := by
  have lo : 0 < q := lt_of_lt_of_le (by decide) hd.large
  have hc := hd.folds_active.image (jump_periodic hd.base_per)
    (fun y _ => (hd.cd_base lo y).continuousAt.continuousWithinAt)
  obtain ⟨_,⟨y,hy,rfl⟩,hm⟩ := hc.exists_near (hx.mono fun h => mem_image_of_mem _ h)
  exact ⟨_, hd.safe _ hy, hm⟩

variable [ClipAPI]

theorem near_safe {x : Hy Sp} (hx : Ev (x ∈ closure d.active)) {u : Hy (Ten ℝ)}
    (hu : ‖u - d.u.uncurry x‖ ≺ 1) : Ev (Safe d.γ u) := by
  obtain ⟨_,hs,hn⟩ := safe_value hd hx
  have hdn := ((near_nhds_iff (a := 0) (x := u-d.u.uncurry x)).mpr
    (by simpa only [dist_zero_right] using hu)).add hn
  simp only [zero_add, sub_add_cancel] at hdn
  exact hdn.ev ((ClipAPI.isOpen_safe _).mem_nhds hs)

def Green (d : Deck) (u : State) :=
  ∀ x ∈ closure d.active, Safe d.γ (u.uncurry x)

theorem close_green {ξ : Hy Dial} {u : Hy State} (h : d.Close ξ u) : Ev (Green d u) := by
  obtain ⟨B,hb,hs⟩ := h.state
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => near_safe hd hx ?_
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (hb.mono fun h =>
    Iso_eval h (mem_univ (x 0)) (sp x))).trans_strict
      ((Budget.little_base.mp hs).strict (.of_forall one_ne_zero))

theorem Green.clip {u : State} (h : Green d u) (ξ) : MatchClip d.γ (d.scene ξ) u :=
  ClipAPI.matchClip (fun x hx => h x (subset_closure (sensors hd hx)))

end

/-! ## West agreement -/

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout]
  [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Fill.Data] [Cusp.Engine] [Wizard]

def air (e : Cal.Env) : Setting := (show0 e).scene.envBase.uncurry

namespace Admiral

variable {e : Cal.Env} (h : Admiral e)
include h

theorem shelf_quiet {x : Sp} (hx : x ∈ shelf e) :
    Quiet (show0 e).scene (air e) x :=
  quiet (round_cube h.firm hx.1)
    (by rw [h.on.shrink, Setup.shrink_senders]; exact fun hy => h.off_locus hx (.inr hy)) rfl

theorem setting (ξ) :
    ((west e).scene ξ).envBase.uncurry = air e := by
  unfold air
  rw [h.on.shrink]
  unfold Deck.scene Setup.shrink Scene.envBase
  rw [h.shrink.rate, h.shrink.localS]

theorem west_quiet (ξ) {x : Sp} (hx : x ∈ round (west e)) :
    Quiet ((west e).scene ξ) (air e) x := by
  rw [← h.setting 0]
  exact deck_quiet h.firm ξ hx (by rw [h.shrink.locus]; exact notMem_empty x)

theorem hears : Hears (show0 e).scene ((Fill.rim e).cap 0) where
  shaped := ⟨⊤, ⟨h.on.studio.setup.smooth, h.on.studio.paint⟩,
    h.on.studio.timed, h.on.studio.setup.periodic.span_pos⟩
  region := h.open_cap _
  sensors := by
    rw [h.on.shrink, Setup.shrink_sensors]
    intro x hx
    have hf : (Fill.rim e).f x < -2 := (h.grown.locus (.inl hx)).1
    exact hf.trans (by norm_num : (-2:ℝ) < 0)

theorem setting_bound (n : ℕ) : JB (shelf e) n 1 (air e) := by
  have hs : (show0 e).scene.Smooth (⊤ + 1) := by
    simpa using (show (show0 e).scene.Smooth ⊤ from
      ⟨h.on.studio.setup.smooth, h.on.studio.paint⟩)
  have hp : Function.Periodic (show0 e).scene.envBase (west e).P :=
    h.shrink.period.symm ▸ h.on.studio.periodic.envBase
  exact h.folds.bound (jump_periodic hp) fun _ _ =>
    (hs.envBase.cd.of_le (by norm_cast; exact le_top)).contDiffAt

theorem take_F (b : Band e.θ) :
    (b.take (show0 e).toTake).F = (show0 e).scene.F b.u := by
  change _ + (show0 e).damp.op (show0 e).k b.u = _
  rw [h.off, He.Damp.op_off, add_zero]
  rfl

theorem take_dF (b : Band e.θ) (v) :
    (b.take (show0 e).toTake).dF v = (show0 e).scene.dF b.u v := by
  change _ + (show0 e).damp.op (show0 e).k v = _
  rw [h.off, He.Damp.op_off, add_zero]
  rfl

variable {p : Hy (Cue e)}

private theorem tiny_force {u : Hy State} {f : Hy TenField}
    (hu : u ≺₀g[pulse.poly, Iso (Fill.order e.θ) univ] 1)
    (hf : Ev (EqOn f u.uncurry (west e).apron)) :
    Negl pulse (west e).apron (fathom e) f := by
  obtain ⟨B,hb,hs⟩ := hu
  have hj : JB univ (fathom e) B u.uncurry := JB.of_iso
    ⟨B, hb.mono (fun h' => Iso_of_le h' (h.through_sound.trans (by
      unfold Turf.sound Fill.order; omega))), .rfl⟩
  exact ((hj.restrict (subset_univ _)).eqOn h.open_apron (hf.mono fun h => h.symm)).negl (by
    ugrow [hs])

/-- The raw field already satisfies the local equation through the apron,
with negligible error. -/
theorem quiet_cargo (hp : CueIn 6 p) :
    Negl pulse (west e).apron (fathom e) (plain (air e) ((cargo e).fn p)) := by
  have chair := h.grown.round.chair p hp
  apply h.tiny_force chair.source
  filter_upwards [chair.eqn] with _ he x hx
  rw [h.take_F] at he
  exact ((h.shelf_quiet (h.apron_shelf hx)).law _).eval.symm.trans (he (h.apron_cap hx))

theorem quiet_slope (hp : CueIn 6 p) {s : Sting e} (hs : s.Good) :
    Negl pulse (west e).apron (fathom e)
      (slope (air e) ((cargo e).fn p) ((cargo e).grad p s)) := by
  obtain ⟨_, follow⟩ : ∃ pages : Hy (ℤ → Page),
      Band.Follow (((Fill.arc e).fn p).take (show0 e).toTake) (Album.Base.venue e + 4)
        (Fill.order e.θ) ((Fill.arc e).grad p s) pages ((Fill.rim e).cap 2) := by
    cases s with
    | tangent v => exact ⟨_, h.grown.round.vel p hp v hs⟩
    | nil z i b =>
      cases b
      · exact ⟨_, h.grown.round.nil p hp z hs i 1 (.const _)⟩
      · exact ⟨_, h.grown.round.nil p hp z hs i (-Complex.I) (.const _)⟩
  apply h.tiny_force follow.source
  filter_upwards [follow.eqn] with _ he x hx
  rw [h.take_dF] at he
  rw [cargo, Arc.grad_map]
  exact (((h.shelf_quiet (h.apron_shelf hx)).law _).deval _ 0).symm.trans (he (h.apron_cap hx))

end Admiral

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail
