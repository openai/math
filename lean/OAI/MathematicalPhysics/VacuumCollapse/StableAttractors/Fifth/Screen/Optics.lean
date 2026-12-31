module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Eikonal and trial ray geometry

We solve a small-scale Hamilton-Jacobi problem (near the origin and
reference direction) by inverting the ray map from the slicing plane.
See `foot_event`, `event_through`, `grad_phi`, `event_velocity`. These
calculations are exact local geometry; the domain is the print patch
ball used for the Ret API. `Flight` collects some properties along trial
rays in this ball. We locate the seat center and covector, and identify
through-rays near the calibration aim on the slice as also within the
smaller *test prism* in the short time window (`event_prism`,
`Wide.near_box`).

Inputs for a good epoch: `Ladder` for exponent separation,
`ShortRoutes` for ray estimates on the patch and `Ep.Photo`
for the metric and shorter-range geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance EvRW Price VDom

open Ep (K l)
open scoped Accelerate FastAdditive EstAuto
open Ret (grad)
open scoped Topology

/-! ## First-order calculations

Record a tangent and its image; with `push` one can continue a chain
and identify using `unique`. -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Tangent (f : E → F) (x v : E) (u : F) : Prop where
  diff : DifferentiableAt ℝ f x
  eqn : fderiv ℝ f x v = u

namespace Tangent

variable {x v : E} {u : F} {f : E → F}

theorem atPoint (hf : DifferentiableAt ℝ f x) (v : E) :
    Tangent f x v (fderiv ℝ f x v) := ⟨hf, rfl⟩

theorem unique (hf : Tangent f x v u) {g : E → F} {w : F}
    (hg : Tangent g x v w) (h : f =ᶠ[𝓝 x] g) : u = w := by
  rw [← hf.eqn, ← hg.eqn, h.fderiv_eq]

theorem seq {g : F → G} {w : G} (hf : Tangent f x v u) (hg : Tangent g (f x) u w) :
    Tangent (fun x => g (f x)) x v w where
  diff := hg.diff.comp x hf.diff
  eqn := by
    rw [fderiv_fun_comp _ hg.diff hf.diff, ContinuousLinearMap.comp_apply, hf.eqn, hg.eqn]

theorem push {g : F → G} (hf : Tangent f x v u) (hg : DifferentiableAt ℝ g (f x)) :
    Tangent (fun x => g (f x)) x v (fderiv ℝ g (f x) u) :=
  hf.seq (.atPoint hg _)

theorem const (u : F) : Tangent (fun _ => u) x v 0 :=
  ⟨differentiableAt_const _, by rw [fderiv_fun_const]; rfl⟩

theorem id (x v : E) : Tangent (fun y => y) x v v :=
  ⟨differentiableAt_id, by rw [fderiv_fun_id]; rfl⟩

theorem pair {g : E → G} {w : G} (hf : Tangent f x v u) (hg : Tangent g x v w) :
    Tangent (fun x => (f x, g x)) x v (u, w) where
  diff := hf.diff.prodMk hg.diff
  eqn := by
    rw [hf.diff.fderiv_prodMk hg.diff, ← hf.eqn, ← hg.eqn]
    rfl

theorem map (hf : Tangent f x v u) (L : F →L[ℝ] G) :
    Tangent (fun x => L (f x)) x v (L u) :=
  hf.seq ⟨L.differentiableAt, by rw [L.fderiv]⟩

theorem fst {f : E → F × G} {u : F × G} (hf : Tangent f x v u) :
    Tangent (fun y => (f y).1) x v u.1 :=
  hf.map (.fst ..)

theorem snd {f : E → F × G} {u : F × G} (hf : Tangent f x v u) :
    Tangent (fun y => (f y).2) x v u.2 :=
  hf.map (.snd ..)

theorem coord {n : ℕ} {f : E → X n} {u : X n} (hf : Tangent f x v u) (i : Fin n) :
    Tangent (fun y => f y i) x v (u i) :=
  hf.map (.proj i)

theorem cons {n : ℕ} {f : E → ℝ} {u : ℝ} {g : E → X n} {w : X n}
    (hf : Tangent f x v u) (hg : Tangent g x v w) :
    Tangent (fun y => X.cons (f y) (g y)) x v (X.cons u w) :=
  (hf.pair hg).map (X.consEquiv n).toContinuousLinearEquiv.toContinuousLinearMap

end Tangent

end

theorem grad_eq {f : X 4 → ℝ} {x p : X 4}
    (h : ∀ v : X 4, fderiv ℝ f x v = p ⬝ᵥ v) :
    grad f x = p := by
  funext i
  change fderiv ℝ f x (axis _ i) = p i
  rw [h, axis_pi, dotProduct_single, mul_one]

theorem grad_dot {f : X 4 → ℝ} (x v : X 4) : grad f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [dotProduct_comm, fderiv_eq_sum]
  rfl

/-! ## Trial rays -/

/-- Reference point on the slice with its unit direction. -/
abbrev post : Ray.Phase 3 := (0, pole)

variable [Epoch]

section
variable [Cur] (c : Tint)
@[expose] section

/-- Nominal centered metric. -/
def metric := Ep.print0 c.sender

/-- Trial ray at a given time. -/
def track (p : Ray.Phase 3 × ℝ) := Ep.trialRay c.sender p.1 p.2

/-- Spacetime event of the trial ray there. -/
def event (p : Ray.Phase 3 × ℝ) := Ep.trialEvent c.sender p.1 p.2

/-- Spacetime momentum there. -/
def mom (p : Ray.Phase 3 × ℝ) := Ep.trialCov c.sender p.1 p.2

/-- Raised ray covector. -/
def raised (p : Ray.Phase 3 × ℝ) := (metric c (event c p)).inv.mv (mom c p)

/-- Through any given event, from given direction. -/
def through (p : X 3 × X 4) : Ray.Phase 3 × ℝ :=
  ((foot c p, p.1), p.2 0)

end

theorem track_zero (z : Ray.Phase 3) : track c (z, 0) = z :=
  Ray.flow_self

theorem event_time (p : Ray.Phase 3 × ℝ) : event c p 0 = p.2 := rfl

theorem event_zero (z : Ray.Phase 3) : event c (z, 0) = X.cons 0 z.1 := by
  change X.cons 0 (track c (z, 0)).1 = _
  rw [track_zero]

theorem event_post : event c (post, 0) = 0 := by
  rw [event_zero]
  exact X.cons_zero_zero

end

private theorem flight_pos : 0 < l := Epoch.tiny_pos _

private theorem cap_pos : 0 < Ep.z := Epoch.tiny_pos _

theorem Around.mag {w : ℋ (X 3)} (hw : Around pole w) : K.Mag 0 w := by
  have hn : pole ≠ 0 := by
    intro he
    have : (-1 : ℝ) = 0 := congrFun he 0
    exact (neg_ne_zero.mpr one_ne_zero) this
  vdom [hw, hn, flight_pos]

section Rays
open scoped Est

variable [ShortRoutes]

theorem trial_flows (c : Tint) {p : ℋ (Ray.Phase 3 × ℝ)} (hp : Around (post, 0) p) :
    Ev (Ray.Flows (metric c) 0 0 p.2 p.1) :=
  (ShortRoutes.route c p.2 p.1 (Scale.Bd.zero.cons hp.fst.fst.here)
    hp.fst.snd.mag hp.snd.here).1

theorem track_sends (c : Tint) : Sends (track c) (post, 0) post := by
  refine Sends.of_glide (fun p hp => ?_) (.congr .refl (Ev.all (track_zero ..).symm))
  have hs := (ShortRoutes.route c p.2 p.1 (Scale.Bd.zero.cons hp.fst.fst.here)
    hp.fst.snd.mag hp.snd.here).2
  have i := Sends.id (post, (0 : ℝ))
  have g := ((Sends.const (v := (0 : ℋ ℝ)) .refl).pair (i.snd.pair i.fst)).glide hp
  exact (g.kthenD hs :)

theorem event_sends (c : Tint) : Sends (event c) (post, 0) 0 :=
  (Sends.id (post, (0 : ℝ))).snd.cons (track_sends c).fst

/-! ### Position inversion -/

variable [Ladder]

section
variable (c : Tint) {p : ℋ (Ray.Phase 3 × ℝ)}

private theorem position_inverse :
    ShearInv (position c) (unshear (position c) ((0, pole), 0)) ((0, pole), 0) 0 := by
  have s : Sends (position c) ((0, pole), 0) 0 := by
    have i := Sends.id (((0 : ℝ), pole), (0 : X 3))
    exact (track_sends c).fst.comp ((i.snd.pair i.fst.snd).pair i.fst.fst)
  refine s.unshear .refl (r := 1) (by dominance only) ?_
  -- At time zero position is the identity as a function of starting position.
  evt [(s.glide .refl).diff] with hd
  intro v
  rw [one_smul]
  have i := Tangent.id 0 v
  refine (((Tangent.const (0, pole)).pair i).push hd).unique i (Filter.Eventually.of_forall ?_)
  exact fun z => congrArg Prod.fst (track_zero c (z, pole))

theorem foot_sends : Sends (foot c) (pole, 0) 0 := by
  have i := Sends.id (pole, (0 : X 4))
  exact (position_inverse c).toSends.comp (((i.snd.coord 0).pair i.fst).pair i.snd.tail)

theorem through_sends : Sends (through c) (pole, 0) (post, 0) := by
  have i := Sends.id (pole, (0 : X 4))
  exact ((foot_sends c).pair i.fst).pair (i.snd.coord 0)

theorem foot_event (hp : Around (post, 0) p) : Ev (foot c (p.1.2, event c p) = p.1.1) := by
  have h := (position_inverse c).left ((hp.snd.pair hp.fst.snd).pair hp.fst.fst)
  change Ev (foot c (p.1.2, X.cons p.2 _) = p.1.1)
  simp only [foot, X.cons_zero, X.tail_cons]
  exact h

theorem through_event (hp : Around (post, 0) p) : Ev (through c (p.1.2, event c p) = p) := by
  evt [foot_event c hp] with he
  simp only [through, he, event_time, Prod.mk.eta]

theorem event_through {u : ℋ (X 3 × X 4)} (hu : Around (pole, 0) u) :
    Ev (event c (through c u) = u.2) := by
  have i := Sends.id (pole, (0 : X 4))
  have h := (position_inverse c).right ((((i.snd.coord 0).pair i.fst).pair i.snd.tail).go hu)
  evt [h]
  change (track c (through c u)).1 = X.tail u.2 at h
  change X.cons (u.2 0) (track c (through c u)).1 = _
  rw [h, X.cons_tail]

theorem foot_slice {w z : ℋ (X 3)} (hw : Around pole w) (hz : Here z) :
    Ev (foot c (w, X.cons 0 z) = z) := by
  simpa only [event_zero] using foot_event c ((hz.around.pair hw).pair .refl)

end

/-! ### Eikonal -/

theorem phi_sends (c : Tint) : Sends (phi c) (pole, 0) 0 where
  go {p} hp := by
    apply Here.around
    exact (((foot_sends c).go hp).here.dot hp.fst.mag.1).mono (by price only)
  glide {p} hp := by
    have hf := ((foot_sends c).glide hp).ksym
      (((foot_sends c).go hp).here.mono (by price only))
    have hw := ((Sends.id _).fst.glide hp).cap hp.fst.mag.1
    suffices K.Sym Ep.z (-Ep.z) (phi c) p from this.drift
    unfold phi
    est

theorem phase_sends (c : Tint) {w : ℋ (X 3)} (hw : Around pole w) :
    Sends (fun x => phi c (w, x)) 0 0 :=
  (phi_sends c).comp ((Sends.const hw).pair (Sends.id _))

omit [Ladder] [ShortRoutes] in
/-- Contact identifies the covector of the eikonal defined using the
ray-foot inverse. -/
private theorem phi_contact [Cur] (c : Tint) (w : X 3) (x : X 4)
    (hd : DifferentiableAt ℝ (foot c) (w, x))
    (he : ∀ᶠ y in 𝓝 x, event c (through c (w, y)) = y)
    (hr : Ray.Flows (metric c) 0 0 (x 0) (through c (w, x)).1) :
    grad (fun y => phi c (w, y)) x = mom c (through c (w, x)) := by
  apply grad_eq
  intro v
  have df : DifferentiableAt ℝ (fun y => foot c (w, y)) x :=
    hd.comp x ((differentiableAt_const w).prodMk differentiableAt_id)
  have hit : ∀ᶠ y in 𝓝 x, (track c (through c (w, y))).1 = y.tail :=
    he.mono fun _ e => congrArg X.tail e
  have ct := Ray.contact_slice differentiableAt_id (df.prodMk (differentiableAt_const w)) hr hit v
  rw [fderiv_id] at ct
  change fderiv ℝ (fun y => foot c (w, y) ⬝ᵥ w) x v =
    Ray.cov (metric c (event c (through c (w, x)))) 0 (track c (through c (w, x))).2 ⬝ᵥ v
  rw [he.self_of_nhds, fderiv_dot df (differentiableAt_const w)]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply,
    dotProduct_zero, zero_add]
  rw [dotProduct_comm]
  exact ct.symm

/-- Eikonal gradient is momentum of the through-ray. -/
theorem grad_phi (c : Tint) {w : ℋ (X 3)} {x : ℋ (X 4)}
    (hw : Around pole w) (hx : Here x) :
    Ev (grad (fun y => phi c (w, y)) x = mom c (through c (w, x))) := by
  have h := hw.pair hx.around
  have he : Ev (∀ᶠ y in 𝓝 x, event c (through c (w, y)) = y) :=
    hx.around.germ (fun _ hy => (event_through c (hw.pair hy) :))
  evt [((foot_sends c).glide h).diff, he,
    trial_flows c ((through_sends c).go h)] with hd he hr
  exact phi_contact c w x hd he hr

theorem grad_phi_event (c : Tint) {p : ℋ (Ray.Phase 3 × ℝ)}
    (hp : Around (post, 0) p) :
    Ev (grad (fun y => phi c (p.1.2, y)) (event c p) = mom c p) := by
  evt [grad_phi c hp.fst.snd ((event_sends c).go hp).here,
    through_event c hp] with h g
  rw [h, g]

end Rays

section

/-! ## Metric at the print patch -/

variable [Ep.Photo]

section
variable (c : Tint) {x : ℋ (X 4)} (hx : Here x)
include hx

theorem metric_clear : Ep.ClearPixel (metric c) x :=
  (Ep.Photo.world c.sender x hx).1

theorem metric_temporal : Ev (Temporal (metric c x)) :=
  (metric_clear c hx).temporal.mono fun h => h.eventually_temporal.self_of_nhds

private theorem metric_adm : K.g.Adm (metric c x) :=
  ⟨metric_temporal c hx, (metric_clear c hx).size.of_ordinary⟩

theorem metric_bd : K.Bd 0 (metric c x) :=
  (metric_clear c hx).cap.kval

theorem metric_inv_bd : K.Bd 0 (metric c x).inv :=
  Scale.Bd.zero_iff.mpr (metric_adm c hx).inv

theorem metric_00 : K.Mag 0 ((metric c x).inv 0 0) := by
  evrw [(metric_temporal c hx).mono fun h => Temporal.inv_zero h]
  have h := metric_adm c hx
  dominance only [h.lapse, h.lo_lapse]

theorem metric_glide : Glide (metric c) x :=
  Gauge.Drift.kof_pd (metric_clear c hx).cap.uc fun i =>
    ((metric_clear c hx).jets [i] (by simp)).kmono (by price only)

theorem metric_inv_glide : Glide (fun x => (metric c x).inv) x :=
  ((metric_glide c hx).mat_inv ((metric_temporal c hx).mono fun h => h.lorentz.det)
    (metric_adm c hx).inv (by dominance only [cap_pos])).mono (by dominance only)

end

theorem metric_sends (c : Tint) : Sends (metric c) 0 (metric c 0) :=
  .of_glide (fun _ hx => metric_glide c hx.here) .refl

theorem metric_inv_sends (c : Tint) :
    Sends (fun x => (metric c x).inv) 0 (metric c 0).inv :=
  .of_glide (fun _ hx => metric_inv_glide c hx.here) .refl

/-! ## Covectors on the trial rays -/

variable [ShortRoutes]

section
variable (c : Tint) {p : ℋ (Ray.Phase 3 × ℝ)} (hp : Around (post, 0) p)

/-- Future null ray covector with unit transversality to the slice and regularity. -/
structure Flight (c : Tint) (p : ℋ (Ray.Phase 3 × ℝ)) : Prop where
  null : Ev ((metric c (event c p)).inv.bil (mom c p) (mom c p) = 0)
  pos : Ev (0 < raised c p 0)
  mag : K.Mag 0 (raised c p 0)
  mom_glide : Glide (mom c) p
  raised_glide : Glide (raised c) p
  mom_bd : K.Bd 0 (mom c p)
  raised_bd : K.Bd 0 (raised c p)

include hp

theorem flight : Flight c p := by
  have hx := ((event_sends c).go hp).here
  have ha := metric_adm c hx
  have hp₂ := ((track_sends c).go hp).snd.mag
  have hg := ((event_sends c).glide hp).kthenD (metric_glide c hx)
  have hd : K.g.Dom (K.val ^ (-Ep.z)) 1 := by dominance only [cap_pos]
  -- Twin estimates of covector and velocity as functions of metric and spatial momentum.
  have hgt := hg.twin ha.bd hd
  have hpt := ((track_sends c).snd.glide hp).twin (Scale.Bd.zero_iff.mp hp₂.bd) hd
  have hl : K.g.Dom (1 : ℋ ℝ) ‖(track c p).2‖ := by dominance only [hp₂]
  have hc := hgt.cov ha ha hpt hl hl
  have hv := hgt.vel ha ha hpt hl hl
  have hvb : K.Bd 0 (raised c p) := Scale.Bd.zero_iff.mpr hv.left.val
  refine ⟨?_, ?_, ⟨hvb.coord 0, ?_⟩, hc.drift, hv.drift,
    Scale.Bd.zero_iff.mpr hc.left.val, hvb⟩
  · evt [ha.temporal] with ht
    exact (Ray.inv_bil_cov ht (Ray.radicand_nonneg ht le_rfl (track c p).2)).trans (neg_zero)
  · exact (trial_flows c hp).mono fun h => h.good.velocity_pos
  · have h : K.g.Dom (track c p).2 (raised c p 0) := ha.lo_vel _
    dominance only [hp₂, h]

/-- Event velocity: raised momentum normalized by its time component. -/
theorem event_velocity :
    Ev (∀ r : ℝ,
      Tangent (event c) p (0, r) ((r / raised c p 0) • raised c p)) := by
  evt [trial_flows c hp, (flight c hp).pos,
    metric_temporal c ((event_sends c).go hp).here] with h hv ht
  intro r
  have clock : Ray.clock (metric c (event c p)) 0 (track c p).2 = (raised c p 0)⁻¹ := by
    change _ = (Ray.vel _ 0 (track c p).2 0)⁻¹
    rw [Ray.vel_zero ht, inv_div]
    rfl
  have i := Tangent.id p ((0, r) : Ray.Phase 3 × ℝ)
  have j := ((Tangent.const 0).pair (i.snd.pair i.fst)).push (h.reg.diff le_rfl)
  rw [h.fderiv_all, zero_smul, sub_self, map_zero, add_zero] at j
  have k := i.snd.cons j.fst
  rw [Prod.smul_fst, h.good.rhs_fst] at k
  change Tangent (event c) p (0, r)
    (X.cons r (r • Ray.clock (metric c (event c p)) 0 (track c p).2 • X.tail (raised c p))) at k
  rw [clock, ← mul_smul, ← div_eq_mul_inv] at k
  have he := X.cons_smul (r / raised c p 0) (raised c p 0) (X.tail (raised c p))
  rw [div_mul_cancel₀ _ hv.ne', X.cons_tail] at he
  rwa [← he]

end

theorem mom_sends (c : Tint) : Sends (mom c) (post, 0) (mom c (post, 0)) :=
  .of_glide (fun _ hp => (flight c hp).mom_glide) .refl

variable [Ladder]

theorem cov_sends (c : Tint) :
    Sends (fun p : X 3 × X 4 => grad (fun y => phi c (p.1, y)) p.2)
      (pole, 0) (mom c (post, 0)) :=
  ((mom_sends c).comp (through_sends c)).congr fun _ hp =>
    grad_phi c hp.fst hp.snd.here

section
variable (c : Tint) {w : ℋ (X 3)} (hw : Around pole w)
include hw

theorem grad_sends :
    Sends (grad (fun y => phi c (w, y))) 0 (mom c (post, 0)) :=
  ((cov_sends c).comp ((Sends.const hw).pair (Sends.id _)) :)

theorem grad_bd {x : ℋ (X 4)} (hx : Here x) :
    K.Bd 0 (grad (fun y => phi c (w, y)) x) :=
  ((flight c ((through_sends c).go (hw.pair hx.around))).mom_bd).congr
    ((grad_phi c hw hx).mono fun h => h.symm)

end

end

/-! ## Localization of trial events -/

variable {c : Tint} {p : ℋ (Canvas c)} {q : ℋ (Seat c)} {k : ℋ (X 3)}

abbrev Canvas.exit (p : Canvas c) := X.cons 0 p.aim.z

/-- Seat center in trial-ray coordinates. -/
abbrev Seat.place [Cur] (q : Seat c) := (q.aim.origin, q.time)

/-- Near the calibration target on the slice. -/
abbrev NearOut (p : ℋ (Canvas c)) (x : ℋ (X 4)) :=
  K.Bd (-c.h) (x - p.exit)

theorem Ready.exit_prism (hp : Ready p) : Ep.Prism p.exit :=
  .cons .zero hp.where_

theorem Near.out {z : ℋ (X 3)} (hz : Near p z) : NearOut p (X.cons 0 z) := by
  simp only [NearOut, Canvas.exit, ← X.cons_sub, sub_self]
  exact Scale.Bd.zero.cons hz.bd

theorem short_here {E : Type} [Norm E] {x : ℋ E} (hx : K.Bd (-l) x) : Here x :=
  hx.mono (by price only [flight_pos])

section
variable [Ep.Photo]

theorem event_prism {z : ℋ (Ray.Phase 3)} {t : ℋ ℝ}
    (hz : Ep.TestBox z) (ht : K.Bd (-l) t) : Ep.Prism (event c (z, t)) :=
  (Ep.Photo.short c.sender 0 t z .zero ht hz).1.stays.event ht

theorem Ready.origin_bd (hp : Ready p) :
    K.Bd (-(10 * l)) (p.aim.origin - post) := by
  change K.Bd _ (p.aim.z - 0, p.aim.w - pole)
  simp only [sub_zero]
  exact hp.z_bd.prodMk hp.w_close

theorem Ready.origin_ball (hp : Ready p) : Around post p.aim.origin :=
  hp.origin_bd.mono (by price only [flight_pos])

theorem Ready.w_here (hp : Ready p) : Around pole p.aim.w := hp.origin_ball.snd

theorem prism_here {x : ℋ (X 4)} (hx : Ep.Prism x) : Here x :=
  short_here hx.bd

variable [Ladder]

theorem prism_shift {x y : ℋ (X 4)} (hx : Ep.Prism x) (h : K.Bd (-c.h) (y - x)) : Ep.Prism y := by
  have g := Ep.Prism.of_bd (h.mono (by price only [height c]))
  simpa only [sub_add_cancel] using g.add hx

theorem NearOut.prism {x : ℋ (X 4)} (hx : NearOut p x) (hp : Ready p) : Ep.Prism x :=
  prism_shift hp.exit_prism hx

theorem NearOut.here {x : ℋ (X 4)} (hx : NearOut p x) (hp : Ready p) : Here x :=
  prism_here (hx.prism hp)

theorem NearOut.out {x : ℋ (X 4)} (hx : NearOut p x) (hp : Ready p) : Ret.Out x := by
  refine ⟨hx.here hp, ?_⟩
  have h := hx.coord 0
  simp only [Canvas.exit, Pi.sub_apply, X.cons_zero, sub_zero] at h
  exact h.mono (by price only [height c])

variable [ShortRoutes]

theorem Wide.near_foot (hk : Wide p k) {x : ℋ (X 4)} (hx : NearOut p x) :
    Near p (foot c (Aim.dir k, x)) := by
  have ho := foot_slice c hk.w_here hk.z_here
  have he := prism_here hk.exit_prism
  have h := (foot_sends c).lip (hk.dir_here.pair (hx.here hk.toReady).around)
    (hk.w_here.pair he.around) (hk.angle.prodMk hx :)
  change Ev (foot c (p.aim.w, p.exit) = _) at ho
  evrw [ho] at h
  exact h

theorem Wide.near_box (hk : Wide p k) {x : ℋ (X 4)} (hx : NearOut p x) :
    Ep.TestBox (through c (Aim.dir k, x)).1 :=
  ⟨(hk.near_foot hx).pos hk.toReady, hk.testDir⟩

end

/-! ## Center of a spot -/

omit [Epoch] in
private theorem valid_time_icc {u : ℝ} (h : c.ValidTime u) :
    u ∈ Set.Icc (-1 : ℝ) (-0.2) := by
  cases c <;> dsimp only [Tint.ValidTime] at h <;> price only [h]

namespace Seated

theorem valid_time (hq : Seated q) : Ev (c.ValidTime (q.aim.u q.j)) := by
  evt [hq.time, hq.mem] with h h'
  exact h _ h'

theorem schedule (hq : Seated q) :
    Ev (q.time ∈ Set.Icc (-1.5 * Ret.flight) (-0.1 * Ret.flight)) := by
  evt [hq.valid_time] with h
  have hp : 0 < Ret.flight := Real.rpow_pos_of_pos K.pos _
  change Ret.flight * q.aim.u q.j ∈ _
  price only [hp, valid_time_icc h]

theorem time_bd (hq : Seated q) : K.Bd (-l) q.time := by
  have hu := hq.schedule
  unfold Ret.flight at hu
  vdom [hu]

variable [Ep.Photo]

theorem place_bd (hq : Seated q) : K.Bd (-l) (q.place - (post, (0 : ℝ))) :=
  (hq.origin_bd.mono (by price only [flight_pos])).prodMk (hq.time_bd.sub .zero)

theorem place_ball (hq : Seated q) : Around (post, 0) q.place :=
  short_here hq.place_bd

theorem center_prism (hq : Seated q) : Ep.Prism q.center :=
  event_prism hq.origin_box hq.time_bd

theorem center_bd (hq : Seated q) : K.Bd (-l) q.center :=
  hq.center_prism.bd

theorem center_here (hq : Seated q) : Here q.center :=
  prism_here hq.center_prism

theorem track_dir (hq : Seated q) : Ep.TestDir (track c q.place).2 :=
  (Ep.Photo.short c.sender 0 q.time q.aim.origin .zero hq.time_bd hq.origin_box).1.stays.dir

variable [ShortRoutes]

theorem centered (hq : Seated q) : Flight c q.place :=
  flight c hq.place_ball

theorem mom_close (hq : Seated q) : K.Bd (-l) (mom c q.place - mom c (post, 0)) :=
  (mom_sends c).lip hq.place_ball .refl hq.place_bd

theorem center_mom [Ladder] (hq : Seated q) :
    Ev (grad (fun y => phi c (q.aim.w, y)) q.center = q.trio.k) :=
  (grad_phi_event c hq.place_ball :)

end Seated

/-! ## Tuning the direction -/

namespace Tune

variable [Ladder] [Ep.PrismWindow] {m : PlotKind} {κ : ℋ (ℝ → X 3)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem at_dir (hk : Tune p m κ)
    (f : ℋ (X 3 → E))
    (hf : ∀ w : ℋ (X 3), Around pole w → K.Sym Ep.z 0 f w) :
    K.Plot m (fun t => f (Aim.dir (κ t))) := by
  refine fixed_eval _ _ hk.dir_plot hk.fine_angle (b := 0) ?_
  intro w hw
  have v := hk.base.dir_here.trans (y := w) (by dominance only [hw, height c])
  exact (hf w v).kcost (by price only [height c])

theorem at_dir_sends (hk : Tune p m κ)
    {f : ℋ (X 3 → E)} (hf : Sends f pole 0) :
    K.Plot m (fun t => f (Aim.dir (κ t))) :=
  hk.at_dir _ (fun _ hw => (hf.glide hw).cap ((hf.go hw).here.mono (by price only)))

theorem phase_plot [ShortRoutes] (hk : Tune p m κ) {x : ℋ (X 4)} (hx : Here x) :
    K.Plot m (fun t => phi c (Aim.dir (κ t), x)) :=
  (hk.at_dir_sends ((phi_sends c).comp ((Sends.id _).pair (Sends.const hx.around))) :)

end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
