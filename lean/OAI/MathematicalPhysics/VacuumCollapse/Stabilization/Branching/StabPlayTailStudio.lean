module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailAdapter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Indicial
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Tail optics: zooming at a station

A comoving chart, with slot motion under variation. We can work smoothly
in its variables and expand the wave operator there, to first order in the
variation. We keep rates fixed.

Used both to drive the tail calculus on lanes and to check that high-frequency
probe solutions match the prescribed tip data through the wedge.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching
open Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
variable {θ : Turf}

local notation "Z" => V 4

namespace Stab.Take

section
variable (τ : Take θ) (o : Song θ)

/-- Varied cusp input. -/
def shiftTip (σ : ℝ) : Cusp.Input θ := τ.tip + σ • songTip o

/-- Chart (comoving to physical). -/
def playOut (σ : ℝ) := Frame.chart (τ.varFrame o σ) ∘ τ.rates.roll 0

/-- Chart inverse. -/
def playIn (σ : ℝ) := τ.rates.unroll 0 ∘ Frame.unchart (τ.varFrame o σ)

/-- Wave in comoving variables. -/
def playLC (σ : ℝ) := τ.rates.zLC 0 (τ.shiftTip o σ).alc

/-- Red LC to first order. -/
def redOp (σ : ℝ) := redLC (τ.tip.alc + σ • τ.tip.dalc (songTip o))

/-- Leading wave in comoving variables. -/
def topOp (σ : ℝ) (z : Z) := (τ.redOp o σ (z 0)).leading τ.rates

lemma shiftTip_zero : τ.shiftTip o 0 = τ.tip := by simp [shiftTip]

lemma varFrame_zero : τ.varFrame o 0 = τ.frame := by simp [varFrame]
lemma playOut_zero : τ.playOut o 0 = rewind τ := by rw [playOut, varFrame_zero]; rfl
lemma playIn_zero : τ.playIn o 0 = unwind τ := by rw [playIn, varFrame_zero]; rfl

lemma playLC_zero : τ.playLC o 0 = τ.rates.zLC 0 τ.tip.alc := by rw [playLC, shiftTip_zero]
lemma redOp_zero : τ.redOp o 0 = redLC τ.tip.alc := by simp [redOp]

lemma topOp_zero : τ.topOp o 0 = topLC τ.rates τ.tip.alc := by
  funext z; rw [topOp, redOp_zero]; rfl

variable (σ : ℝ)

lemma playOut_time (z) : τ.playOut o σ z 0 = z 0 := rfl
lemma playIn_time (x) : τ.playIn o σ x 0 = x 0 := rfl

lemma shiftTip_u : (τ.shiftTip o σ).u.uncurry = τ.u.uncurry + σ • o.u.uncurry := rfl
lemma shiftTip_frame : (τ.shiftTip o σ).frame = τ.varFrame o σ := rfl
lemma shiftTip_env : (τ.shiftTip o σ).env = τ.tip.env := by
  have e : (τ.shiftTip o σ).s = τ.tip.s := by
    change τ.tip.s + σ • 0 = _
    simp
  funext x; unfold Cusp.Input.env; rw [e]
end

variable {τ : Take θ} {o : Song θ}

lemma playIn_out {σ z} (h : (τ.varFrame o σ (z 0)).OK) :
    τ.playIn o σ (τ.playOut o σ z) = z := by
  rw [playIn, playOut, Function.comp_apply, Function.comp_apply,
    Frame.unchart_chart (z := τ.rates.roll 0 z) h, Frame.Rates.unroll_roll]

lemma playOut_in {σ x} (h : (τ.varFrame o σ (x 0)).OK) :
    τ.playOut o σ (τ.playIn o σ x) = x := by
  rw [playOut, playIn, Function.comp_apply, Function.comp_apply,
    Frame.Rates.roll_unroll, Frame.chart_unchart h]

lemma playLC_eq {σ z} (h : (τ.varFrame o σ (z 0)).OK)
    (cd : ContDiffAt ℝ 2 (τ.varFrame o σ) (z 0)) :
    τ.playLC o σ z =
      let x := τ.playOut o σ z
      τ.rates.d 0 (z 0) • ((τ.shiftTip o σ).lc x).push (j2 (τ.playIn o σ) x) := by
  let x := τ.playOut o σ z
  have u : ContDiffAt ℝ 2 (Frame.unchart (τ.varFrame o σ)) x :=
    Frame.cd_unchart cd h
  have e : Frame.unchart (τ.varFrame o σ) x = τ.rates.roll 0 z := Frame.unchart_chart h
  dsimp only
  rw [playIn, j2_comp (τ.rates.contDiff_unroll 0).contDiffAt u, e, LC.push_comp]
  rfl

open Function (uncurry)

structure Spins (τ : Take θ) (o : Song θ) (k : ℕ∞ω) (σ t : ℝ) : Prop where
  ok : (τ.varFrame o σ t).OK
  cd : ContDiffAt ℝ k (uncurry (τ.varFrame o)) (σ,t)

namespace Spins
open SmoothBranching.Extensions

variable {k : ℕ∞ω} {σ t : ℝ} {x z : Z}

lemma of_le {n : ℕ∞ω} (h : τ.Spins o k σ t) (e : n ≤ k) : τ.Spins o n σ t :=
  ⟨h.ok, h.cd.of_le e⟩

lemma slice (h : τ.Spins o k σ t) : ContDiffAt ℝ k (τ.varFrame o σ) t :=
  h.cd.comp₂ contDiffAt_const contDiffAt_id

private lemma tick {y : ℝ × Z} : ContDiffAt ℝ k (fun z : ℝ × Z => z.2 0) y :=
  contDiffAt_pi.mp contDiffAt_snd _

lemma there (h : τ.Spins o k σ (z 0)) (hk : k ≠ ∞) :
    ∀ᶠ w in 𝓝 (σ,z), τ.Spins o k w.1 (w.2 0) := by
  have ht : Tendsto (fun w => (w.1, w.2 0)) (𝓝 (σ,z)) (𝓝 (σ,z 0)) :=
    (contDiffAt_fst.prodMk (tick (k := k))).continuousAt
  filter_upwards [ht.eventually (h.cd.eventually hk),
    ht.eventually (h.cd.continuousAt.eventually h.ok.eventually)] with _ a b
  exact ⟨b,a⟩

lemma left (h : τ.Spins o k σ (z 0)) :
    ∀ᶠ w in 𝓝 (σ,z), τ.playIn o w.1 (τ.playOut o w.1 w.2) = w.2 :=
  ((h.of_le (show 0 ≤ k from bot_le)).there (by decide)).mono fun _ g => playIn_out g.ok

lemma right (h : τ.Spins o k σ (x 0)) :
    ∀ᶠ w in 𝓝 (σ,x), τ.playOut o w.1 (τ.playIn o w.1 w.2) = w.2 :=
  ((h.of_le (show 0 ≤ k from bot_le)).there (by decide)).mono fun _ g => playOut_in g.ok

lemma eq (h : τ.Spins o 2 σ (z 0)) :
    τ.playLC o σ z =
      let x := τ.playOut o σ z
      τ.rates.d 0 (z 0) • ((τ.shiftTip o σ).lc x).push (j2 (τ.playIn o σ) x) :=
  playLC_eq h.ok h.slice

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.go {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g (f x)) : ContDiffAt ℝ k (g ∘ f) x := hg.comp x hf

lemma vf (h : τ.Spins o k σ (z 0)) :
    ContDiffAt ℝ k (fun w => τ.varFrame o w.1 (w.2 0)) (σ,z) :=
  Wedge.go (x := (σ,z)) (contDiffAt_fst.prodMk tick) h.cd

lemma chart (h : τ.Spins o k σ (z 0)) :
    ContDiffAt ℝ k (fun w => Frame.chart (τ.varFrame o w.1) w.2) (σ,z) :=
  tick.tx (Frame.Slot.cd_X h.vf contDiffAt_snd.sp)

lemma unchart (h : τ.Spins o k σ (x 0)) :
    ContDiffAt ℝ k (fun w => Frame.unchart (τ.varFrame o w.1) w.2) (σ,x) :=
  tick.tx (Frame.Slot.cd_inv h.vf contDiffAt_snd.sp h.ok)

lemma out_cd (h : τ.Spins o k σ (z 0)) :
    ContDiffAt ℝ k (uncurry (τ.playOut o)) (σ,z) :=
  Wedge.go (x := (σ,z)) (contDiffAt_fst.prodMk
    ((τ.rates.contDiff_roll 0).contDiffAt.comp _ contDiffAt_snd))
    (h.chart (z := τ.rates.roll 0 z))

lemma in_cd (h : τ.Spins o k σ (x 0)) :
    ContDiffAt ℝ k (uncurry (τ.playIn o)) (σ,x) :=
  (τ.rates.contDiff_unroll 0).contDiffAt.comp _ h.unchart

lemma alc_cd (h : τ.Spins o (k + 2) σ (z 0))
    (hc : ContDiffAt ℝ k (fun w => (τ.shiftTip o w.1).lc w.2)
      (σ,Frame.chart (τ.varFrame o σ) z)) :
    ContDiffAt ℝ k (fun w => (τ.shiftTip o w.1).alc w.2) (σ,z) := by
  let x := Frame.chart (τ.varFrame o σ) z
  have hu : ContDiffAt ℝ k (fun w => j2 (Frame.unchart (τ.varFrame o w.1)) w.2) (σ,x) :=
    Cusp.cd_j2_param (f := fun σ => Frame.unchart (τ.varFrame o σ)) (h.unchart (x := x))
  have hch := contDiffAt_fst.prodMk (h.of_le le_self_add).chart
  have cp := Wedge.go hch (hc.prodMk hu)
  have c := LC.push_cd.contDiffAt.comp _ cp
  unfold Cusp.Input.alc Cusp.Input.al
  simp_rw [shiftTip_frame]
  exact c

lemma play_cd (h : τ.Spins o (k + 2) σ (z 0))
    (hc : ContDiffAt ℝ k (fun w => (τ.shiftTip o w.1).lc w.2) (σ,τ.playOut o σ z)) :
    ContDiffAt ℝ k (uncurry (τ.playLC o)) (σ,z) := by
  have ca := h.alc_cd (z := τ.rates.roll 0 z) hc
  have cr : ContDiffAt ℝ k (fun w => τ.rates.roll 0 w.2) (σ,z) :=
    (τ.rates.contDiff_roll 0).contDiffAt.comp _ contDiffAt_snd
  have cp := (Wedge.go (contDiffAt_fst.prodMk cr) ca).prodMk
    (Wedge.go cr (j2_cd (τ.rates.contDiff_unroll 0).contDiffAt le_rfl))
  have c := LC.push_cd.contDiffAt.comp _ cp
  exact ((τ.rates.contDiff_d 0).contDiffAt.comp _ tick).smul c
end Spins

lemma play_deriv {z : Z}
    (hc : ContDiffAt ℝ 1 (fun w => (τ.shiftTip o w.1).alc w.2) (0,τ.rates.roll 0 z)) :
    HasDerivAt (fun σ => τ.playLC o σ z)
      (τ.rates.zLC 0 (τ.tip.dalc (songTip o)) z) 0 := by
  let y := τ.rates.roll 0 z
  have d : HasDerivAt (fun σ => (τ.shiftTip o σ).alc y) (τ.tip.dalc (songTip o) y) 0 :=
    ((hc.comp₂ contDiffAt_id contDiffAt_const).differentiableAt one_ne_zero).hasDerivAt
  let P : LC SymIx ℝ →ₗ[ℝ] LC SymIx ℝ := {
    toFun := fun l => l.push (j2 (τ.rates.unroll 0) y)
    map_add' := fun _ _ => LC.add_push ..
    map_smul' := fun _ _ => LC.smul_push .. }
  exact (P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ d).const_smul (τ.rates.d 0 (z 0))

end Stab.Take

namespace Wedge

namespace Studio

section
variable (τ : Take θ) (M : Mold)

abbrev dom := M.D τ.view 2 2
abbrev cone := M.core τ.view 2
def fog (t : ℝ) := τ.rates.d 0 t ^ (0.44 * θ.α)

/-- Zoom regime in the past. -/
structure Far (z : Hy Z) : Prop where
  tiny : τ.rates.d 0 (z 0) ≺ 1
  bound : ‖sp z‖ ≲ 1
  inside : Ev (rewind τ z ∈ dom τ M)
  scale : τ.rates.d 0 (z 0) ≲ τ.view.ρ (rewind τ z)

structure Base : Prop where
  valid : θ.Valid
  rates : τ.rates.Valid θ.a
  per : 0 < τ.P
  ok (t) : (τ.frame t).OK
  periodic : Function.Periodic τ.frame τ.P
  env : ContDiff ℝ ∞ τ.tip.env
  isOpen : IsOpen (dom τ M)
  inner : ∃ ε > 0, ∀ x ∈ dom τ M, ‖τ.view.coord x‖ ≤ ε → τ.view.coord x ∈ (cone τ M).space
  ki {x} : x ∈ dom τ M → sp x ∈ Ha.ki
  good {x} : x ∈ dom τ M → Reduced.Good (τ.u.uncurry x)
  u_cd {x} : x ∈ dom τ M → ContDiffAt ℝ ∞ τ.u.uncurry x
  frame (t : Hy ℝ) : AllJetAt .base 1 τ.frame t
  zoom : Zoom .base (cone τ M) 1 (0.44 * θ.α) τ.tip.alc
  w_neg (t) : (redLC τ.tip.alc t).w < 0
  red_periodic : Function.Periodic (redLC τ.tip.alc) τ.P

structure Mix (B : Budget) (o : Hy (Song θ)) (A : Hy (ℝ → ℝ)) : Prop extends Base τ M where
  du (k : ℕ) (x : Hy Z) : Ev (x ∈ dom τ M) → Ev (ContDiffAt ℝ k o.u.uncurry x)
  dframe (t : Hy ℝ) : AllJetAt B (A t) (fun s => (o.slots s).frame) t
  dzoom : Zoom B (cone τ M) A (0.44 * θ.α) (τ.tip.dalc (songTip o))

end

/-! ### Setup from a station -/
end Studio

open Wedge.Studio
section
variable [Cusp.Engine] [Gear.Climate] {s : Show θ} {M : Mold}

lemma Vocal.env_tip (h : Vocal s s.toTake M) : ContDiff ℝ ∞ s.tip.env := by
  have c : ContDiff ℝ ∞ s.tip.s.uncurry := h.base_on.studio.setup.smooth.localS.cd
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (j1_cd c.contDiffAt (by decide)).prodMk contDiffAt_const

variable [Tracks] [RegularityAPI]

lemma Vocal.tip_motion (h : Vocal s s.toTake M) : s.tip.Motion univ where
  toBase := ⟨h.base_on.reg.toFine, h.base_on.reg.base⟩
  law := h.base_on.law
  qclass _ _ := h.sounds.smooth_slots.contDiffAt.of_le (by decide)

variable [StationAPI] [MoldAPI] [Cusp.AlignAPI] [Cusp.LocatorAPI]

lemma Vocal.studio (h : Vocal s s.toTake M) : Base s.toTake M := by
  have ha : |(2:ℝ)| ≤ 2 := by norm_num
  have w := (h.windows (ev_const.mpr ha)).alc
  obtain ⟨ε,hε,hf⟩ := h.built.fit
  have ki {x} (hx : x ∈ dom s.toTake M) : sp x ∈ Ha.ki :=
    (h.built.inside x (le_of_lt ((M.mem_D ..).mp hx).1)).le
  let g := h.base_on
  exact {
    valid := h.valid
    rates := g.reg.bright.valid
    per := g.pos
    ok := fun t => g.reg.ok t trivial
    periodic := fun t => congrArg Cusp.Slots.frame (g.period_slots t)
    env := h.env_tip
    isOpen := (hf.roomy_D ha ha).isOpen
    inner := ⟨ε,hε,fun _ => hf.sector_of_mem ha ha⟩
    ki := ki
    good := fun hx => g.studio.good _ _ (ki hx)
    u_cd := fun hx => h.sounds.away.std_contDiffAt hx
    frame := fun t => (h.sounds.slots t).fst
    zoom := w.zoom
    w_neg := fun t =>
      (Cusp.AlignAPI.aligned h.valid (h.tip_motion.lamp h.valid) (mem_univ t)).w_neg
    red_periodic := fun t => ev_const.mp w.periodic t 0 }

lemma Vocal.studio_mix (h : Vocal s s.toTake M)
    {B : Budget} {o : Hy (Song θ)} {A : Hy (ℝ → ℝ)}
    (ho : WInput B s.toTake M.lo o A) (hr : Ev (o.rates = 0)) :
    Mix s.toTake M B o A where
  toBase := h.studio
  du k x hx := ((h.sounds_song ho).away.coord k x hx).cd
  dframe t := ((h.sounds_song ho).slots t).fst
  dzoom := (h.windows (ev_const.mpr (show |(2:ℝ)| ≤ 2 by norm_num))).tangent ho hr

end

namespace Studio

variable {τ : Take θ} {M : Mold}

/-! ### Base zoom -/
namespace Base
open SmoothBranching.Ultra.Extensions

variable (h : Base τ M)
include h

lemma weights : τ.rates.Weights := h.rates.weights

lemma cd_frame : ContDiff ℝ ∞ τ.frame :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_infty.mpr fun _ =>
    ev_const.mp (h.frame _ _).cd

lemma red (t : Hy ℝ) : AllJetAt .base 1 (redLC τ.tip.alc) t :=
  h.zoom.red _ (.of_forall trivial)

lemma cd_red : ContDiff ℝ ∞ (redLC τ.tip.alc) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_infty.mpr fun _ =>
    ev_const.mp (h.red _ _).cd

lemma per_limit {E : Type*} [TopologicalSpace E] {f : ℝ → E} (t : Hy ℝ)
    (hp : Function.Periodic f τ.P) (cf : Continuous f) : ∃ s, Near (𝓝 (f s)) (f t) := by
  have c : IsCompact (range f) := hp.image_Icc h.per 0 ▸ isCompact_Icc.image cf
  obtain ⟨_,⟨s,rfl⟩,hn⟩ := c.exists_near (.of_forall (mem_range_self t))
  exact ⟨s,hn⟩

lemma frame_limit (t : Hy ℝ) : ∃ s, Near (𝓝 (τ.frame s)) (τ.frame t) :=
  h.per_limit _ h.periodic h.cd_frame.continuous

lemma w_limit (t : Hy ℝ) : ∃ w, w < 0 ∧ Near (𝓝 w) (redLC τ.tip.alc t).w := by
  obtain ⟨s,n⟩ := h.per_limit t h.red_periodic h.cd_red.continuous
  refine ⟨_, h.w_neg s, n.map_nhds (f := LC.w) ?_⟩
  exact (continuous_apply_apply _ _ |>.comp continuous_fst).continuousAt

lemma w_unit (t : Hy ℝ) : 1 ≲ (redLC τ.tip.alc t).w := by
  obtain ⟨w,n,hn⟩ := h.w_limit t
  obtain ⟨s,hs,e⟩ := exists_between n
  have b : -s ≲ -(redLC τ.tip.alc t).w :=
    .of_le (ev_const.mpr (neg_nonneg.mpr e.le))
      ((hn.mem (gt_mem_nhds hs)).mono fun j => neg_le_neg j.le)
  ugrow [b,e.ne]

lemma coord (z) : τ.view.coord (rewind τ z) = sp (τ.rates.roll 0 z) := by
  have e := congrArg sp (Frame.unchart_chart (z := τ.rates.roll 0 z) (h.ok _))
  rw [Frame.unchart, sp_tx] at e
  exact e

lemma unchart_rewind (z) : Frame.unchart τ.frame (rewind τ z) = τ.rates.roll 0 z :=
  Frame.unchart_chart (h.ok _)

end Base

section
variable {t : Hy ℝ}

lemma d_pow_limit (h : τ.rates.d 0 t ≺ 1) {p : ℝ} (hp : 0 < p) :
    Near (𝓝 0) (τ.rates.d 0 t ^ p) := by
  have c : ContinuousAt (fun s : ℝ => s ^ p) 0 :=
    continuousAt_id.rpow_const (.inr hp.le)
  simpa only [Real.zero_rpow hp.ne'] using (near_zero_iff.mpr h).map_nhds c

lemma dil_limit (h : τ.rates.d 0 t ≺ 1) (hw : τ.rates.Weights) :
    Near (𝓝 0) (τ.rates.dil (t-0)) := by
  simp_rw [← scale_d hw]
  exact near_pi.mpr fun i => d_pow_limit h (hw.weight i).1

lemma roll_limit (hw : τ.rates.Weights) {z : Hy Z} (h : τ.rates.d 0 (z 0) ≺ 1)
    (hb : ‖sp z‖ ≲ 1) : Near (𝓝 0) (sp (τ.rates.roll 0 z)) := by
  have d : ‖τ.rates.dil (z 0-0)‖ ≺ 1 := by simpa using near_nhds_iff.mp (dil_limit h hw)
  rw [near_nhds_iff]
  simp only [Frame.Rates.roll, sp_tx, dist_zero_right]
  have e : ‖τ.rates.dil (z 0-0) * sp z‖ ≲ ‖τ.rates.dil (z 0-0)‖ * ‖sp z‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_mul_le ..))
  ugrow [e,d,hb]
end

variable {z : Hy Z}

lemma Far.fog (hz : Far τ M z) : fog τ (z 0) ≺ 1 :=
  near_zero_iff.mp (d_pow_limit hz.tiny (by unfold Turf.α; positivity))

lemma Base.roll_limit (h : Base τ M) (hz : Far τ M z) :
    Near (𝓝 0) (sp (τ.rates.roll 0 z)) :=
  Studio.roll_limit h.weights hz.tiny hz.bound

lemma Base.zoomAt (h : Base τ M) (hz : Far τ M z) : ZoomAt (cone τ M) 0 z where
  domain := by
    obtain ⟨ε,hε,hi⟩ := h.inner
    filter_upwards [hz.inside,(h.roll_limit hz).mem (Metric.ball_mem_nhds _ hε)] with _ hx he
    rw [Metric.mem_ball, dist_zero_right] at he
    have g := hi _ hx
    rw [h.coord] at g
    exact ⟨trivial,g he.le⟩
  sp_bound := hz.bound
  d_bound := by change τ.rates.d 0 (z 0) ≲ 1; ugrow [hz.tiny]
  adapted := .inl (by
    have g := hz.scale
    simp_rw [View.ρ, h.coord] at g
    exact g)

lemma Base.error (h : Base τ M) (hz : Far τ M z) :
    AllJetAt .base (fog τ (z 0))
      (τ.rates.zLC 0 τ.tip.alc - topLC τ.rates τ.tip.alc) z := by
  have e := h.zoom.error (h.zoomAt hz)
  simp only [Pi.one_apply, one_mul] at e
  exact e

/-! ### Zoom with variation -/

private lemma lead_aff {I : Type} [DecidableEq I] (l l' : LC I ℝ) (r : Frame.Rates) (s : ℝ) :
    (l + s • l').leading r = l.leading r + s • l'.leading r := by
  simp [LC.leading, LC.w, LC.a, LC.b, Prod.mk_add_mk, Matrix.single_add,
    ← Pi.single_smul, ← Pi.single_add]
  refine ⟨add_add_add_comm .., ?_⟩
  rw [smul_sub,mul_add,mul_left_comm _ s,add_smul,smul_smul]
  abel

lemma top_deriv {o : Song θ} (x : Z) :
    HasDerivAt (fun σ => τ.topOp o σ x)
      (topLC τ.rates (τ.tip.dalc (songTip o)) x) 0 := by
  simp_rw [Take.topOp, Take.redOp, redLC, Pi.add_apply, Pi.smul_apply, lead_aff]
  exact hasDerivAt_linearize ..

variable {B : Budget} {A : Hy (ℝ → ℝ)}

namespace Mix

section
variable {o : Hy (Song θ)} (h : Mix τ M B o A)
include h

lemma frame_var (t : Hy ℝ) : TJetAt B (A t) 1 (τ.varFrame o) t :=
  .linearize ((h.frame _).mono_budget B.base_le) ((h.dframe _).mono (by ugrow []))

lemma red_op (t : Hy ℝ) : TJetAt B (A t) 1 (τ.redOp o) t :=
  .linearize ((h.red _).mono_budget B.base_le)
    ((h.dzoom.red t (.of_forall trivial)).mono (by ugrow []))

lemma red_z (x : Hy Z) : TJetAt B (A (x 0)) 1 (fun σ y => τ.redOp o σ (y 0)) x :=
    TJetAt.comp_centered (x := x) (f := fun _ y => y 0) (h.red_op (x 0))
      (.stationary ((jet_sub_id (B := B) (z := x)).apply 0))

lemma top (x : Hy Z) : TJetAt B (A (x 0)) 1 (τ.topOp o) x := by
  unfold Take.topOp
  exact (h.red_z x).leading (r := fun _ _ => τ.rates)
    (.const (by ugrow []))

lemma spins (t : Hy ℝ) (k : ℕ) : Ev (τ.Spins o k 0 t) := by
  filter_upwards [(h.frame_var t).cd k] with _ cd
  exact ⟨by rw [Take.varFrame_zero]; exact h.ok _, cd⟩

variable {x : Hy Z}

omit h in
private lemma low {k : ℕ} : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma u_var (hx : Ev (x ∈ dom τ M)) (k : ℕ) :
    Ev (ContDiffAt ℝ k (fun w => (τ.shiftTip o w.1).u.uncurry w.2) (0,x)) := by
  filter_upwards [hx,h.du k x hx] with _ hx hd
  simp_rw [Take.shiftTip_u]
  exact (go (x := ((0:ℝ),x)) contDiffAt_snd ((h.u_cd hx).of_le low)).add
    (contDiffAt_fst.smul (go (x := ((0:ℝ),x)) contDiffAt_snd hd))

lemma lc_cd (hx : Ev (x ∈ dom τ M)) (k : ℕ) :
    Ev (ContDiffAt ℝ k (fun w => (τ.shiftTip o w.1).lc w.2) (0,x)) := by
  filter_upwards [hx,h.u_var hx (k + 2)] with _ hx c
  rw [Nat.cast_add,Nat.cast_ofNat] at c
  have cj := Cusp.cd_j2_param (f := fun σ => (τ.shiftTip o σ).u.uncurry) c
  have cp := (go (x := ((0:ℝ),x)) contDiffAt_snd ((h.env.of_le low).contDiffAt)).prodMk cj
  unfold Cusp.Input.lc
  simp_rw [Take.shiftTip_env]
  exact go cp ((Reduced.lin_cd (by rw [Take.shiftTip_zero]; exact h.good hx)).of_le low)

lemma play_cd (hz : Ev (rewind τ z ∈ dom τ M)) (k : ℕ) :
    Ev (ContDiffAt ℝ k (Function.uncurry (τ.playLC o)) (0,z)) := by
  filter_upwards [h.spins (z 0) (k + 2), h.lc_cd hz k] with _ g c
  rw [Nat.cast_add,Nat.cast_ofNat] at g
  exact g.play_cd (by rw [Take.playOut_zero]; exact c)

lemma play_deriv (hz : Ev (rewind τ z ∈ dom τ M)) :
    Ev (∀ᶠ y in 𝓝 z, HasDerivAt (fun σ => τ.playLC o σ y)
      (τ.rates.zLC 0 (τ.tip.dalc (songTip o)) y) 0) := by
  filter_upwards [h.spins (z 0) (1+2), h.lc_cd hz 1] with _ g c
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at g
  rw [Nat.cast_one] at c
  have ca := g.alc_cd (z := τ.rates.roll 0 z) (by rw [Take.varFrame_zero]; exact c)
  have t : ContinuousAt (fun y => ((0:ℝ),τ.rates.roll 0 y)) z :=
    continuousAt_const.prodMk ((τ.rates.contDiff_roll (k := 0) 0).continuous.continuousAt)
  filter_upwards [t.eventually (ca.eventually (by decide))] with y cy
  exact Take.play_deriv cy

lemma error (hz : Far τ M z) :
    TJetAt B (A (z 0)) (fog τ (z 0)) (τ.playLC o - τ.topOp o) z := by
  apply TJetAt.of_hasDeriv _ _ (h.dzoom.error (h.zoomAt hz))
  · filter_upwards [h.play_deriv hz.inside] with _ hd
    exact hd.mono fun y d => d.sub (top_deriv y)
  · intro k
    filter_upwards [h.play_cd hz.inside k,(h.top z).cd k] with _ c d
    exact c.sub d
  · simp_rw [Pi.sub_apply,Take.playLC_zero,Take.topOp_zero]
    exact ((h.toBase.error hz).mono_budget B.base_le)

lemma nice (hz : Far τ M z) :
    Nice B (A (z 0)) (fog τ (z 0)) (τ.playLC o)
      (fun σ y => (τ.redOp o σ (y 0)).redR τ.rates) z := by
  refine Nice.of_leading (r := fun _ _ => τ.rates) (h.red_z z)
    (.const (by ugrow [])) ?_ (h.error hz) ?_
  · simp_rw [Take.redOp_zero]
    ugrow [h.w_unit (z 0)]
  · ugrow [hz.fog]
end

variable {o : Song θ} (h : Mix τ M B o A)
include h

lemma smooth_spin (t : ℝ) : τ.Spins o ∞ 0 t where
  ok := (ev_const.mp (h.spins t 0)).ok
  cd := contDiffAt_infty.mpr fun k => (ev_const.mp (h.spins t k)).cd

lemma smooth_u {x : Z} (hx : x ∈ dom τ M) :
    ContDiffAt ℝ ∞ (fun w => (τ.shiftTip o w.1).u.uncurry w.2) (0,x) :=
  contDiffAt_infty.mpr fun _ => ev_const.mp (h.u_var (ev_const.mpr hx) _)

lemma smooth_red (t : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry (τ.redOp o)) (0,t) :=
  contDiffAt_infty.mpr fun k => ev_const.mp ((h.red_op t).cd k)

end Mix

/-! ### Reading comoving jets on the physical scale -/

section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy X} {d a : Hy ℝ}

/-- From isotropically scaled coordinates back to physical jets. -/
lemma read_scale {f : Hy (X → E)} {k : ℕ}
    (hf : JetAt B k a (fun y => f (x + d • y)) 0)
    (hd : Ev (d ≠ 0)) (hb : d ≲[B] 1) :
    JetAt B k (a / d ^ k) f x := by
  let L : Hy (X →L[ℝ] X) := d⁻¹ • ContinuousLinearMap.id ℝ X
  have lm : ‖L‖ ≲[B] d⁻¹ := by simp only [L,norm_smul]; ugrow []
  have p : max 1 ‖L‖ ^ k ≲[B] (d⁻¹) ^ k :=
    (Budget.Bound.max (by ugrow [hd,hb]) lm).pow k
  simp_rw [inv_pow] at p
  let g : Hy (X → E) := fun y => f (x + d • y)
  have j : JetAt B k (a / d ^ k) (fun y => g (L y)) 0 := by
    apply JetAt.of_bound ((p.mul hf.bound).trans (by ugrow []))
    filter_upwards [hf.cd] with _ c
    have cd : ContDiffAt ℝ k g (L 0) := by rwa [map_zero]
    exact ⟨cd.comp 0 L.contDiff.contDiffAt, by simpa using jnorm_comp_clm L cd⟩
  refine (JetAt.comp_add_left (-x) (by simpa using j)).congr ?_
  filter_upwards [hd] with _ hd
  exact .of_forall fun y => by simp [g,L,smul_inv_smul₀ hd]

lemma scaled_id (hb : d ≲[B] 1) :
    AllJetAt B 1 (fun y => (x + d • y) - (x + d • (0:X))) 0 := by
  simpa using ((AllJetAt.id (E := X) (x := 0) (.const _)).const_smul hb)

private lemma scaled_gain {f : Hy (X → E)} (hf : AllJetAt B 1 f x)
    (hb : d ≲[B] 1) (ha : d ≲[B] a) (hv : ‖f x‖ ≲[B] a) :
    AllJetAt B a (fun y => f (x + d • y)) 0 := by
  have df : AllJetAt B 1 (fun y => fderiv ℝ f (x + d • y)) 0 :=
    .comp_centered (by simpa using hf.fderiv) (scaled_id hb)
  intro k
  refine JetAt.of_le (.of_hasFDerivAt
    (((df.const_smul ha).mono (by ugrow [])) k) (by simpa using hv) ?_)
    (.of_forall (Nat.le_succ k))
  filter_upwards [(hf 1).cd] with _ c
  have t : Tendsto (fun y => x + d • y) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (show ContinuousAt (fun y => x + d • y) 0 by fun_prop)
  filter_upwards [t.eventually (c.eventually (by decide))] with y cy
  have D := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul d).const_add x
  exact ((cy.differentiableAt (by decide)).hasFDerivAt.comp y D).congr_fderiv (by ext; simp)

lemma narrow {w : Hy ℝ} {f : Hy (ℝ → X → E)} (hf : TJetAt B w 1 f x)
    (hd : Ev (d ≠ 0)) (hb : d ≲[B] 1) (ha : d ≲[B] a) (hv : ‖f 0 x‖ ≲[B] a) :
    TJetAt B (w / d) a (fun σ y => f σ (x + d • y)) 0 := by
  have h : TJetAt B w 1 (fun σ y => f σ (x + d • y)) 0 :=
    .comp_centered (by simpa using hf) (.stationary (scaled_id hb))
  exact ⟨h.cd,scaled_gain hf.base hb ha hv,h.tan.mono (by ugrow [ha,hd])⟩
end

namespace Mix

variable {o : Hy (Song θ)} (h : Mix τ M B o A)
include h

lemma unchart_sp (hz : Far τ M z) :
    TJetAt B (A (z 0)) 1 (fun σ x => sp (Frame.unchart (τ.varFrame o σ) x)) (rewind τ z) := by
  let x : Hy Z := rewind τ z
  obtain ⟨s,ns⟩ := h.frame_limit (z 0)
  let b := τ.frame s
  have nx : Near (𝓝 (b.X 0)) (sp x) := by
    have c : ContDiffAt ℝ 0 (fun p : Frame.Slot θ.a × V 3 => p.1.X p.2) (b,0) :=
      Frame.Slot.cd_X contDiffAt_fst contDiffAt_snd
    simp only [x,rewind,Frame.chart,Function.comp_apply,sp_tx]
    exact (ns.prodMk (h.roll_limit hz)).map_nhds c.continuousAt
  have bx : ‖sp x‖ ≲ 1 := by
    obtain ⟨C,_,hc⟩ := nx.bounded
    exact (Bound.of_le (.of_forall (norm_nonneg _)) (hc.mono fun g => g.le)).trans (.const C)
  have u : TJetAt B (A (z 0)) 1 (fun σ y => τ.varFrame o σ (y 0)) x :=
    TJetAt.comp_centered (x := x) (f := fun _ y => y 0) (h.frame_var (z 0))
      (.stationary ((jet_sub_id (B := B) (z := x)).apply 0))
  have c : ContDiffAt ℝ ∞ (fun p : Frame.Slot θ.a × V 3 => p.1.inv p.2) (b,b.X 0) :=
    Frame.Slot.cd_inv contDiffAt_fst contDiffAt_snd (h.ok s)
  simp_rw [Frame.unchart,sp_tx]
  exact (u.prodMk (.stationary (jet_sp (B.of_bound bx)))).smooth c
    ((by simp_rw [Take.varFrame_zero]; exact ns.prodMk nx))

lemma read_chart (hz : Far τ M z) :
    TJetAt B (A (z 0) / τ.rates.d 0 (z 0)) 1
      (fun σ y => τ.playIn o σ (rewind τ z + τ.rates.d 0 (z 0) • y) - z) 0 := by
  let d : Hy ℝ := τ.rates.d 0 (z 0)
  have p : Ev (0 < d) := .of_forall (τ.rates.d_pos ..)
  have b : d ≲[B] 1 := by unfold d; ugrow [hz.tiny]
  let t : Hy (Z → ℝ) := fun y => (rewind τ z + d • y) 0
  have tc : AllJetAt B 1 (fun y => t y - t 0) 0 :=
    (scaled_id (x := rewind τ z) b).apply 0
  apply TJetAt.pi
  intro i
  simp_rw [Pi.sub_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp_rw [Take.playIn_time]
    apply TJetAt.stationary
    simp only [t,smul_zero,add_zero] at tc
    exact tc
  let a : Hy ℝ := τ.rates.dil (z 0-0) j
  have l : d ≲[B] a := by
    apply B.of_bound
    refine .of_le (p.mono fun e => e.le) ?_
    filter_upwards [p,(near_zero_iff.mpr hz.tiny).mem (gt_mem_nhds zero_lt_one)] with _ pd e
    unfold a d
    rw [← scale_d h.weights]
    exact (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge pd e.le (h.weights.weight j).2)

  have zb : ‖sp z j‖ ≲[B] 1 := ((jet_sp (B.of_bound hz.bound)).apply j).val
  change TJetAt B _ 1 (fun σ y => sp (τ.playIn o σ _) j - sp z j) 0
  refine TJetAt.sub ?_ (.const zb)
  simp_rw [Take.playIn, Function.comp_apply, sp_unroll, Pi.mul_apply, Pi.inv_apply]
  have ei : AllJetAt B a⁻¹ (fun y => (τ.rates.dil (t y - 0) j)⁻¹) 0 := by
    have q := jet_aff_exp_inv tc 0 (.const (τ.rates.speed j))
    simp only [t,smul_zero,add_zero] at q
    exact q
  refine ((TJetAt.stationary ei).mul (narrow ((h.unchart_sp hz).apply j)
    (p.mono fun e => e.ne') b l ?_)).mono (by ugrow [])
  simp_rw [Take.varFrame_zero,h.unchart_rewind,sp_roll,Pi.mul_apply]
  unfold a
  ugrow [zb]

lemma read_physical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Budget} {w a : Hy ℝ} {f : Hy (ℝ → Z → E)} (hz : Far τ M z)
    (le : B ≤ C) (hw : A (z 0) ≲[C] w) (hf : TJetAt C w a f z) (k : ℕ) :
    let d : Hy ℝ := τ.rates.d 0 (z 0)
    let g : Hy (ℝ → Z → E) := fun σ => f σ ∘ τ.playIn o σ
    JetAt C k (a / d ^ k) (g 0) (rewind τ z) ∧
      JetAt C k ((w / d * a) / d ^ k) (delta g) (rewind τ z) := by
  intro d g
  have p : Ev (d ≠ 0) := .of_forall (τ.rates.d_pos ..).ne'
  have b : d ≲[C] 1 := by unfold d; ugrow [hz.tiny]
  have h0 [UIdx] : τ.playIn o 0 (rewind τ z + d • 0) = z := by
    rw [smul_zero,add_zero,← τ.playOut_zero o]
    exact Take.playIn_out (by rw [Take.varFrame_zero]; exact h.ok _)
  have j : TJetAt C (w / d) a (fun σ y => g σ (rewind τ z + d • y)) 0 := by
    apply TJetAt.comp_centered (g := f)
    · simp_rw [h0]; exact hf.mono_w (by ugrow [p,b])
    · simp_rw [h0]
      exact ((h.read_chart hz).mono_budget le).mono_w (by unfold d; ugrow [hw])
  exact ⟨read_scale (j.base k) p b, read_scale (j.tan k) p b⟩

end Mix
end Studio

/-! ### The overlap: comoving to lane charts -/

namespace TailDeck

variable {n : ℕ} (a : TailDeck θ n)

abbrev A := a.f.A a.τ a.i
abbrev B := a.f.B a.τ

lemma χ_eq (σ) : a.χ σ = a.τ.playOut a.song σ ∘ a.A := by
  funext y
  simp only [χ,Take.playOut,A,Fleet.A,unwind,Function.comp_apply,Frame.Rates.roll_unroll]
  rfl

lemma ζ_eq (σ) : a.ζ σ = a.B ∘ a.τ.playIn a.song σ := by
  funext x
  simp only [ζ,Take.playIn,B,Fleet.B,rewind,Function.comp_apply,Frame.Rates.roll_unroll]
  rfl

lemma η (t : ℝ) : a.run.η t = (a.τ.rates.d 0 t) ^ (0.4 * θ.α) := by
  rw [Frame.Rates.d_eq, ← Real.exp_mul]
  change Real.exp (0.4 * θ.α * a.τ.rates.κ * t) = _
  congr 1; ring

structure Overlap (y z : Z) : Prop where
  chart : a.Chart y (rewind a.τ z)
  spins (t) : a.τ.Spins a.song ∞ 0 t
  euler : ∀ᶠ x in 𝓝 (rewind a.τ z), ∀ σ, a.euler σ x = (a.τ.shiftTip a.song σ).lc x

variable {a}

/-- The Eulerian operator agrees with the cusp near the tails of any
incoming lane. -/
lemma Parameters.overlap (h : a.Parameters) {M : Mold} {C : Budget} {w : Hy (ℝ → ℝ)}
    (g : Mix a.τ M C a.song w)
    {y z : Hy Z} (hz : Near atBot (z 0))
    (hc : Ev (a.Chart y (rewind a.τ z))) : Ev (a.Overlap y z) := by
  filter_upwards [hz.ev h.past, hc] with _ e c
  obtain ⟨el,ed⟩ := e _ _ c.on_ rfl
  refine ⟨c,g.smooth_spin,?_⟩
  filter_upwards [el,ed] with x el ed σ
  rw [euler,param,Pi.add_apply,Pi.smul_apply,el,ed,Pi.zero_apply,smul_zero,add_zero,
    Cusp.Input.lc,Take.shiftTip_env]
  rfl

namespace Overlap

variable {y z : Z} (h : a.Overlap y z)
include h

omit h in
lemma B_out {σ z'} (s : (a.τ.varFrame a.song σ (z' 0)).OK) :
    a.B z' = a.ζ σ (a.τ.playOut a.song σ z') := by
  rw [ζ_eq,Function.comp_apply,Take.playIn_out s]

lemma A_zero (v) : a.A v = a.τ.playIn a.song 0 (a.χ 0 v) := by
  rw [χ_eq,Function.comp_apply,Take.playIn_out (h.spins _).ok]

lemma B_eq : a.B z = y := by
  rw [B_out (h.spins _).ok,Take.playOut_zero,h.chart.preimage]

lemma A_eq : a.A y = z := by
  rw [h.A_zero,h.chart.image,← a.τ.playOut_zero a.song]
  exact Take.playIn_out (h.spins _).ok

lemma A_cd : ContDiffAt ℝ ∞ a.A y := by
  have p := contDiffAt_const (c := (0:ℝ)) |>.prodMk (contDiffAt_id (x := y) (𝕜 := ℝ) (n := ∞))
  rw [funext h.A_zero]
  have d := go p (go (contDiffAt_fst.prodMk h.chart.χ_cd) (h.spins _).in_cd)
  exact d

lemma B_cd : ContDiffAt ℝ ∞ a.B z := by
  have p := contDiffAt_const (c := (0:ℝ)) |>.prodMk (contDiffAt_id (x := z) (𝕜 := ℝ) (n := ∞))
  have c : ContDiffAt ℝ ∞ (Function.uncurry a.ζ) (0,a.τ.playOut a.song 0 z) := by
    rw [Take.playOut_zero]; exact h.chart.ζ_cd
  rw [funext fun v => B_out (a := a) (z' := v) (h.spins (v 0)).ok]
  have d := go p (go (contDiffAt_fst.prodMk (h.spins (z 0)).out_cd) c)
  exact d

lemma B_left : ∀ᶠ v in 𝓝 y, a.B (a.A v) = v := by
  have t : Tendsto (fun v => ((0:ℝ),v)) (𝓝 y) (𝓝 (0,y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually h.chart.left_inv] with v hv
  rw [B_out (h.spins _).ok, ← Function.comp_apply (f := a.τ.playOut a.song 0), ← χ_eq]
  exact hv

lemma rechart :
    ∀ᶠ w in 𝓝 (0,z), Rechart a.B w.2 (a.B w.2) 1
      (a.τ.playLC a.song w.1 w.2) (a.run.l w.1 (a.B w.2)) := by
  have cd : ContDiffAt ℝ 2 a.B z := h.B_cd.of_le (by decide)
  have t : Tendsto (fun w => (w.1,a.τ.playOut a.song w.1 w.2))
      (𝓝 (0,z)) (𝓝 (0,rewind a.τ z)) := by
    rw [← a.τ.playOut_zero a.song]
    exact (contDiffAt_fst.prodMk (h.spins (z 0)).out_cd).continuousAt
  filter_upwards [t.eventually h.chart.right_inv, t.eventually (continuousAt_snd.eventually h.euler),
    ((h.spins (z 0)).of_le (show 2 ≤ _ by decide)).there (by decide),
    continuousAt_snd.eventually (cd.eventually (by decide))]
  rintro ⟨σ,v⟩ eq he s c
  let x := a.τ.playOut a.song σ v
  have inv : a.χ σ (a.B v) = x := by rw [B_out s.ok]; exact eq
  change Rechart a.B v (a.B v) 1 (a.τ.playLC a.song σ v) (a.run.l σ (a.B v))
  refine ⟨rfl,c,fun p => ?_,one_ne_zero,?_⟩
  · let T : Z →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    exact DFunLike.congr_fun ((T.hasFDerivAt.comp v
      (c.differentiableAt (by decide)).hasFDerivAt).unique T.hasFDerivAt) p
  have ci : ContDiffAt ℝ 2 (a.τ.playIn a.song σ) x :=
    (s.in_cd (x := x)).comp₂ contDiffAt_const contDiffAt_id
  have l : a.τ.playIn a.song σ x = v := Take.playIn_out s.ok
  rw [l_eq,inv,he,ζ_eq,j2_comp (by rwa [l]) ci,l,LC.push_comp,s.eq]
  dsimp only
  rw [LC.smul_push,one_smul]
  rfl

lemma coefficients : ∀ᶠ w in 𝓝 (0,y),
    a.run.l w.1 w.2 = (a.τ.playLC a.song w.1 (a.A w.2)).push (j2 a.B (a.A w.2)) := by
  have t : Tendsto (fun w => (w.1,a.A w.2)) (𝓝 ((0:ℝ),y)) (𝓝 (0,z)) := by
    rw [← h.A_eq]
    exact continuousAt_fst.prodMk_nhds (h.A_cd.continuousAt.tendsto.comp continuousAt_snd)
  filter_upwards [t.eventually h.rechart,continuousAt_snd.eventually h.B_left]
    with w r e
  have g := r.push
  rwa [e, one_smul] at g

end Overlap
end TailDeck

/-! ### Nice expansions under page chart changes -/

namespace Studio

local notation "T₀" => (Pi.single 0 1 : Z)

structure Rigid (η : Hy ℝ) (F : Hy (Z → Z)) (x : Hy Z) : Prop where
  time : Ev (∀ y, F y 0 = y 0)
  jet : AllJetAt .base 1 (fun y => F y - F x) x
  drift : AllJetAt .base η (fun y => pd 0 F y - T₀) x

namespace Rigid

variable {η : Hy ℝ} {F : Hy (Z → Z)} {x : Hy Z}

private lemma vel {G H : Z → Z} {y : Z}
    (hd : DifferentiableAt ℝ G y) (he : DifferentiableAt ℝ (G - H) y)
    (e : ∀ t : ℝ, H (y + t • T₀) = H y + t • T₀) :
    pd 0 G y - T₀ = pd 0 (G - H) y := by
  have h : DifferentiableAt ℝ H y := by simpa using hd.sub he
  let f := fun t : ℝ => y + t • T₀
  have f0 : f 0 = y := by simp [f]
  have d : HasFDerivAt H (fderiv ℝ H y) (f 0) := by rw [f0]; exact h.hasFDerivAt
  have dy := d.comp_hasDerivAt 0 (hasDerivAt_linearize y T₀)
  rw [show H ∘ f = _ from funext e] at dy
  have eq : pd 0 H y = T₀ := dy.unique (hasDerivAt_linearize ..)
  rw [pd_sub hd h, eq]

private lemma cd_of_jet (h : AllJetAt .base 1 (fun y => F y - F x) x) :
    Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 F y) := by
  filter_upwards [(h 2).cd] with _ c
  have d : ContDiffAt ℝ 2 F x := by simpa using c.add (contDiffAt_const (c := F x))
  exact d.eventually (by decide)

lemma of_page {F₀ : Hy (Z → Z)}
    (ht : Ev (∀ y, F y 0 = y 0)) (hj : AllJetAt .base 1 (sp ∘ F) x)
    (he : AllJetAt .base η (F - F₀) x)
    (hp : Ev (∀ y (t : ℝ), F₀ (y + t • T₀) = F₀ y + t • T₀)) :
    Rigid η F x := by
  have j : AllJetAt .base 1 (fun y => F y - F x) x := by
    refine AllJetAt.pi fun i => Fin.cases ?_
      (fun j => (hj.sub (.const hj.val)).apply j) i
    refine ((jet_sub_id (z := x)).apply 0).congr ?_
    filter_upwards [ht] with _ h
    exact .of_forall fun _ => by simp [h]
  refine ⟨ht,j,(he.pd 0).congr ?_⟩
  filter_upwards [cd_of_jet j,(he 1).cd,hp] with _ c d p
  filter_upwards [c,d.eventually (by decide)] with y cy dy
  exact vel (cy.differentiableAt (by decide)) (dy.differentiableAt (by decide)) (p y)

variable (g : Rigid η F x)
include g

lemma der (i) : AllJetAt .base 1 (pd i F) x :=
  (g.jet.pd i).congr (.of_forall (.of_forall fun _ => (pd_sub_const _).symm))

lemma cross (i j) (h : i = 0 ∨ j = 0) :
    AllJetAt .base η (pd i (pd j F)) x := by
  have east k : AllJetAt .base η (pd k (pd 0 F)) x :=
    (g.drift.pd k).congr (.of_forall (.of_forall fun _ => (pd_sub_const _).symm))
  rcases h with rfl | rfl
  · refine (east j).congr ?_
    filter_upwards [cd_of_jet g.jet] with _ c using c.mono fun y cy => pd_comm cy _ _
  · exact east i

lemma push {w : Hy ℝ} {l : Hy (ℝ → Z → LC SymIx ℝ)} {R : Hy (ℝ → Z → Mat 10 10)}
    (h : Nice .base w η l R x) :
    Nice .base w η (fun σ y => (l σ y).push (j2 F y)) R x := by
  apply h.push (f := fun _ => j2 F)
  · exact .stationary (.pi g.der)
  · exact .stationary (.pi fun i => .pi fun j => (g.der j).pd i)
  · filter_upwards [g.time,cd_of_jet g.jet] with _ t c
    filter_upwards [continuousAt_snd.eventually c] with p cp i
    change pd i F p.2 0 = _
    rw [← pd_apply (cp.differentiableAt (by decide)),funext t,pd_proj]
    simp [eq_comm]
  · refine .stationary ((g.drift.map (spCLM 3)).congr (.of_forall (.of_forall fun y => ?_)))
    change sp (pd 0 F y) = sp (pd 0 F y - T₀)
    rw [sp_sub,sp_single_zero,sub_zero]
  · exact fun i j e => .stationary (g.cross i j (by tauto))

end Rigid
end Studio

end Wedge

namespace Stab.Laser.Ray.Fleet
open SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray.Fleet

open Wedge.Studio

lemma Trip.far {n : ℕ} {f : Fleet n} {τ : Take θ} {M : Mold} {i : Hy (Fin n)}
    {x y z : Hy Z} (t : f.Trip τ i y x z) (hx : Ev (x ∈ dom τ M)) :
    Far τ M z where
  inside := by
    filter_upwards [t.rewind,hx] with _ e h
    rwa [e]
  tiny := by
    suffices e : Ev (τ.rates.d 0 (z 0) = τ.rates.d 0 (y 0)) from by ugrow [e,t.tiny]
    filter_upwards [t.time] with _ e
    rw [e.2]
  bound := by
    refine (Bound.of_ev_eq ?_).trans (Budget.bound_base.mp t.jet_A.val)
    filter_upwards [t.A_eq] with _ e
    rw [Function.comp_apply, e]
  scale := by
    refine (Bound.of_ev_eq ?_).trans (t.scale.trans (Bound.of_ev_eq ?_))
    · filter_upwards [t.time] with _ e
      rw [e.2,e.1]
    · filter_upwards [t.rewind] with _ e
      rw [e]

end Stab.Laser.Ray.Fleet

namespace Wedge.TailDeck

open Wedge.Studio
variable {n : ℕ}

/-- Near the past end of a lane (read forward from a lane point). -/
structure Reach (a : TailDeck θ n) (M : Mold) (y : Hy Z) : Prop where
  mix : Mix a.τ M .base a.song a.run.v
  far : Far a.τ M (a.A y)
  overlap : Ev (a.Overlap y (a.A y))
  trip : a.f.Trip a.τ a.i y (a.f.map a.i y) (a.A y)

namespace Reach

variable {a : TailDeck θ n} {M : Mold} {y : Hy Z} (h : a.Reach M y)
include h

lemma rigid_A : Rigid (a.run.η (y 0)) a.A y := by
  refine Rigid.of_page (.of_forall fun v => Fleet.A_time ..) h.trip.jet_A
    (by simp_rw [a.η]; exact h.trip.err_A) ?_
  refine .of_forall (fun v t => ?_)
  simp [Fleet.A₀,Label.unpack,sp_add,sp_smul,sp_single_zero]
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma rigid_B : Rigid (a.run.η (y 0)) a.B (a.A y) := by
  have e := h.trip.err_B
  simp only [A,Fleet.A_time,← a.η] at e
  refine Rigid.of_page (.of_forall fun _ => rfl) h.trip.jet_B e ?_
  refine .of_forall (fun v t => ?_)
  simp [Fleet.B₀,Label.pack,sp_add,sp_smul,sp_single_zero]
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma fog : Studio.fog a.τ (y 0) ≲ a.run.η (y 0) := by
  have : 0 ≤ θ.α := by unfold Turf.α; positivity
  simp_rw [Studio.fog,a.η]
  refine Bound.of_le (.of_forall (Real.rpow_nonneg (a.τ.rates.d_pos ..).le _)) ?_
  filter_upwards [(near_zero_iff.mpr h.trip.tiny).mem (gt_mem_nhds zero_lt_one)] with _ e
  exact Real.rpow_le_rpow_of_exponent_ge (a.τ.rates.d_pos ..) e.le (by linarith)

lemma nice :
    Nice .base (a.run.v (y 0)) (a.run.η (y 0)) a.run.l (fun σ v => a.run.R σ (v 0)) y := by
  have g := h.mix.nice h.far
  have t (v) : a.A v 0 = v 0 := Fleet.A_time ..
  simp only [t] at g
  have j := h.rigid_B.push (g.mono (Budget.bound_base.mpr h.fog))
  have k := j.comp_centered (f := fun _ => a.A) (.stationary h.rigid_A.jet)
  refine k.congr ?_ ?_
  · exact h.overlap.mono fun g => g.coefficients
  · exact .of_forall (.of_forall fun _ => by dsimp [Function.uncurry]; rw [t]; rfl)

omit h in
private lemma lead_tc (r : Frame.Rates) (l : LC SymIx ℝ) (k) :
    (l.leading r).tc k = -2 * l.w * k 1 := by
  simp [LC.tc,LC.vec,LC.leading,LC.a,Matrix.add_mulVec,Matrix.single_mulVec_eq]
  ring

lemma lower : 1 ≲ (a.run.l 0 y).tc (Pi.single 1 1) := by
  let z : Hy Z := a.A y
  let k (v : Z) : Z := fun i => pd i a.B v 1
  have eq : Ev ((a.run.l 0 y).tc (Pi.single 1 1) = (a.τ.playLC a.song 0 z).tc (k z)) := by
    let p : Z → ℝ := fun v => v 1
    have gp (v) : grad p v = Pi.single 1 1 := by
      funext i
      change pd i p v = _
      simp [p,pd_proj,Pi.single_apply,eq_comm]
    filter_upwards [h.overlap] with _ c
    have u : grad (p ∘ a.B) z = k z :=
      funext fun i => pd_apply (i := i) (c.B_cd.differentiableAt (by decide)) 1
    have e := c.rechart.self_of_nhds.tc (φ := p)
      (contDiffAt_pi.mp contDiffAt_id _)
    rwa [c.B_eq,gp,u,one_mul] at e
  have unit : 1 ≲ (a.τ.topOp a.song 0 z).tc (k z) := by
    simp_rw [Take.topOp,lead_tc,Take.redOp_zero]
    ugrow [h.mix.w_unit (z 0), show 1 ≲ k z 1 from h.trip.lower]
  have j : TJetAt .base (a.run.v (z 0)) 1 (fun _ => k) z :=
    .stationary (.pi fun i => (h.rigid_B.der i).apply 1)
  have err : (a.τ.playLC a.song 0 z - a.τ.topOp a.song 0 z).tc (k z) ≲ Studio.fog a.τ (z 0) * 1 := by
    have u := (h.mix.error h.far).fst
    have e : ‖(a.τ.playLC a.song 0 z - a.τ.topOp a.song 0 z).tc (k z)‖ ≲
        Studio.fog a.τ (z 0) * 1 :=
      Budget.bound_base.mp ((((u.add u.transpose).mulVec j).neg).apply 0).base.val
    ugrow [e]
  have sub (l l' : LC SymIx ℝ) (q) : (l - l').tc q = l.tc q - l'.tc q := by
    simp [LC.tc,LC.vec,LC.a,Matrix.add_mulVec,Matrix.sub_mulVec]
    abel
  simp_rw [sub] at err
  have tiny : Studio.fog a.τ (z 0) ≺ 1 := h.far.fog
  ugrow [unit,err,tiny,eq]

end Reach
end Wedge.TailDeck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
