module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensFollow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayAdmOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensSwing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

/-!
# Capture: incoming host ray vs the wall (guide)

We need the *onset* of the guide turn to high precision, even at
extremely small turn fraction V. We follow its would-be affine
velocity vector in the regular host, computing acceleration in the
original Fermi chart. Working with this vector rather than slice
velocity is convenient as the leading force is exactly the derivative
of a (vector-valued) quadratic in V.

Key output: `wall_turn`, comparison with the unturned trajectory.
In Fermi coordinates the planner controls the force: the defect
of the guide's scaled velocity in the physical background metric is
proportional, at leading order, to V' times the design turn.
Converting to ambient coordinates gives a leading acceleration vector
proportional to V' with coefficient given by the turn in the current
frame (also varying); in other words, the derivative of the first
column of the design frame as it turns. The lower bound on the turn
will thus show this motion is visible on a screen.

This is part of the proof of ELens.10.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EvRW Price VDom

open scoped Accelerate
open Ep Filter Ribbon Gauge

-- Work in one fixed ready lab for uniformity.

set_option linter.unusedSectionVars false

variable [Epoch] [Ladder] [Lab] [Ready]

scoped notation:50 x:51 " ≲ " y:51 => K.g.Dom x y
scoped notation:max "tiny " x:max => ¬ K.Lo 0 x

/-! ## Turn polynomial -/

section
variable [Cur]

def D := ixt 0 design.turn 0
/-- Change of the first column under the null rotation, in frame coordinates.
Its dependence on the rotation parameter is quadratic. -/
def yaw (θ : ℝ) := (Leg.rotation (θ • design.turn)).tp 0 - axis (X 4) 0
def kick (u : ℝ) := design.F.mv (yaw (V u))
def rise (u : ℝ) := W u • (design.frame (V u)).mv D

lemma kick_deriv (u) : HasDerivAt kick (rise u) u := by
  have h : HasDerivAt V (W u) u := Shutter.V_deriv ..
  rw [rise, Leg.frame, Mat.mm_mv, ← Mat.mv_smul]
  exact design.F.clm.hasFDerivAt.comp_hasDerivAt u
    (((rotation_deriv design.turn (V u)).sub_const _).scomp u h)

end

lemma turn_bd : design.turn ≲ 1 := .of_ordinary Ready.turn_speed
lemma F_bd : design.F ≲ 1 := .of_ordinary Ready.frame
lemma D_bd : D ≲ 1 := by
  refine Dom.tuple fun i => ?_
  cases i using tx_cases <;> simp only [D, ixt_zero, ixt_tx, ixt_last]
  · dominance
  · exact turn_bd.coord _
  · dominance

lemma kick_bd (u : ℋ ℝ) : kick u ≲ V u := by
  refine (F_bd.mv (show yaw (V u) ≲ V u from ?_)).trans (by dominance)
  refine Dom.tuple fun i => ?_
  have h : V u • design.turn ≲ V u := by dominance! only [turn_bd]
  cases i using tx_cases <;> simp only [yaw, Pi.sub_apply, rotation_nose, ixt_zero, ixt_last,
    ixt_tx, axis_apply, tx_ne_zero, Fin.reduceEq, ↓reduceIte, sub_self, sub_zero]
  · dominance
  · exact h.coord _
  · dominance! only [h.dot h, (V_arc u).bd]

/-! ## Taper and envelopes -/

def hue [Cur] := ℓ ^ (0.96 : ℝ)
attribute [price_unfold] hue

def envelope [Cur] (u : ℝ) := V u + hue

variable {u : ℋ ℝ}

lemma V_nn (u : ℋ ℝ) : Ev (0 ≤ V u) := .all (Shutter.V_nonneg shutter_pos _)
lemma envelope_V (u : ℋ ℝ) : V u ≲ envelope u := by
  unfold envelope; pay [V_nn u]
lemma envelope_min (u : ℋ ℝ) : hue ≲ envelope u := by
  unfold envelope; pay [V_nn u]

lemma envelope_W (u : ℋ ℝ) :
    tp u ^ 2 ≲ envelope u ∧ W u ≲ envelope u / shutter := by
  suffices h : tp u ^ 2 ≲ envelope u from
    ⟨h, (pulse.W_sym u).val.trans (by unfold tp at h; pay [h, envelope_min u])⟩
  refine (pulse.T_V u).trans ?_
  change V u + ℓ ^ 60 ≲ _
  pay [envelope_V u, envelope_min u]

/-! ## Physical metric near the bend -/

/-- Physical (rescaled) master used to compute G in the Fermi chart. -/
def earth [Cur] (x : X 4) := rawMaster (x - offset)
/-- The corresponding metric from host used for incoming flight.
They are extremely close. -/
def sun [Cur] := Transmit.physical host design.t
def factor [Cur] (t : ℝ) := Real.exp (2 * (design.t - t))

variable {x y : ℋ (X 4)} {r : ℋ ℝ}

lemma earth_sym (h : Near x) : K.g.Sym 3 earth x (fun _ => 1) 1 :=
  (Sym.of_ordinary (Ready.patch h).raw).comp (f := fun x => x - offset)
    ((unit_drift _ _ x).sub (.const _)).fits_one

lemma cap_time (h : Near x) : tiny (x 0 - design.t) := by
  change tiny ((x - bend) 0)
  have d : x - bend ≲ ‖x - bend‖ := by dominance
  unfold Near at h; dominance only [h, d.coord 0]

lemma earth_met (h : Near x) : Ev (MetricAt 1 earth x) := by
  evt [(earth_sym h).uc 1 (by decide), (Ready.patch h).temporal] with a b
  apply MetricAt.of_ev a
  have c : ContinuousAt (fun y => y - offset) x := by fun_prop
  exact (c.eventually b.eventually_temporal).mono fun y d => d.isMetric

lemma factorM {t : ℋ ℝ} (h : tiny (t - design.t)) :
    K.g.Mates (t - design.t) (factor t) 1 := by
  refine .of_right (by dominance) ?_ (by dominance only [h])
  have d : Ev (|2 * (design.t - t)| ≤ 1) := by vdom [h]
  have b : Ev (|factor t - 1| ≤ 2 * |2 * (design.t - t)|) := by
    evt [d]
    exact Real.abs_exp_sub_one_le d
  vdom [b]

lemma factorMag {t : ℋ ℝ} (h : tiny (t - design.t)) :
    K.Mag 0 (factor t) := by dominance only [h, (factorM h).diff]

lemma earth_sun (h : Near x) :
    K.g.Mates (ℓ ^ 2) (earth x) (sun x) ∧
    K.g.Mates (ℓ ^ 2) (fderiv ℝ earth x) (fderiv ℝ sun x) := by
  let f : ℋ Field := rawMaster - niceMaster
  have s := (Ready.patch h).raw_nice
  have e : Ev (sun = fun y => earth y - f (y - offset)) := by
    evt []
    funext y
    simp only [f, sun, niceMaster, earth, natural, Transmit.physical, offset, Pi.sub_apply,
      Nat.reduceAdd, Fin.isValue, X.cons_zero, neg_mul, sub_add_cancel, sub_sub_cancel]
    congr 2
    ring
  constructor
  · refine .of_left (earth_sym h).val ?_ (by pay [])
    exact (s.val.trans (by pay [])).congr (by evt [e]; rw [e, sub_sub_cancel])
  · refine .of_left ((earth_sym h).D_one 0).val ?_ (by pay [])
    have b := s.drift.D_shift (l := 0) (r := ℓ ^ 2) (by decide) (fun _ => by pay [])
    refine b.val.congr ?_
    evt [e, s.uc.diff le_top, (earth_sym h).uc.diff (by decide)] with e d a
    change DifferentiableAt ℝ f (x - offset) at d
    have t := d.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const offset)
    change sun = earth - (f ∘ fun x => id x - offset) at e
    rw [e, (a.hasFDerivAt.sub t).fderiv, sub_sub_cancel]
    rfl

lemma climates (h : Near x) :
    K.g.Adm (earth x) ∧ K.g.Adm (sun x) := by
  have s := host_clear.adm x
  obtain ⟨g, t, a⟩ := exists_temporal_cv s.temporal s.size
  have f : Cv (factor (x 0)) 1 := by
    have d : Cv (factor (x 0) - 1) 0 := by
      rw [cv_zero_iff]; dominance only [cap_time h, (factorM (cap_time h)).diff]
    simpa using d.add (cv_const (a := 1))
  have b : Cv (sun x) g := by simpa using! f.smul a
  have d : Cv (earth x - sun x) 0 := by
    rw [cv_zero_iff]; pay [(earth_sun h).1.diff]
  have e : Cv (earth x) g := by simpa using d.add b
  exact ⟨e.adm t ((earth_met h).mono fun m => m.isMetric.symm),
    b.adm t (s.temporal.mono fun m => (m.smul (Real.exp_pos _)).lorentz.symm)⟩

lemma medium (a : Near x) (b : Near y) (d : x - y ≲ r) (f : ℓ ^ 2 ≲ r) :
    K.g.Mates r (christ earth x) (christ sun y) := by
  have t : tiny (x - y) := by unfold Near at *; vdom [a, b]
  have e : x - y ≲ ‖x - y‖ := by dominance
  have m (z : ℋ (X 4)) (dz : z - y ≲ ‖x - y‖) := earth_sym (b.close
    (show tiny (z - y) by dominance only [t, dz]))
  have d0 : ‖x - y‖ ≲ r := d.norm
  obtain ⟨v, w⟩ := earth_sun b
  have g := ((mates_one e m).mono d0).trans (v.mono f)
  have i := g.inv_adm (climates a).1 (climates b).2
  exact mates_christ i (((mates_one e fun z h => (m z h).D_one 1).mono d0).trans
    (w.mono f))

def acc (g : Field) (x v w : X 4) : X 4 := fun i => (christ g x i).bil v w
lemma acc_conn (g : Field) (x v w : X 4) :
    acc g x v w = (conn g x v).mv w := by
  funext i; unfold acc Mat.bil conn Mat.mv
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ## Acceleration of the wall -/

def J [Cur] (u : ℝ) := jac patch (ax u)
/-- Would-be affine velocity of the wall. -/
def runner [Cur] (u : ℝ) := aim.a u • walk u
def target [Cur] (u : ℝ) := accel G aim.a u

lemma pull_earth : Ev (G = pullMetric patch earth) := by
  evt [jac_patch_eq] with e
  funext q
  rw [pullMetric, e, earth, patch, add_sub_cancel_right]; rfl

section
open StableAttractors.Extensions
variable (h : OpenU u)
include h

lemma J_bd : J u ≲ 1 := h.axis.gc.jac_patch.val
lemma runner_bd : runner u ≲ 1 := h.walk_match.left

/-- Main comparison of acceleration (covariant derivative of the runner)
with leading force, the derivative of the kick. -/
lemma acceleration :
    (J u).mv (target u) - rise u ≲ envelope u := by
  refine Dom.via (y := W u • (J u).mv D) ?_ ?_
  · simp only [← Mat.mv_smul, ← Mat.mv_sub]
    exact ((J_bd h).mv (show target u - W u • D ≲ ℓ + tp u ^ 2 from
      h.focus.force)).trans (by pay [envelope_min u, (envelope_W u).1])
  · have b := (h.axis_frame.mv (.refl D_bd)).diff
    refine (((envelope_W u).2.smul b).trans (by pay [])).congr ?_
    evt []
    have e : (zoomM (aim.a u)).mv D = D := by
      funext i
      simp [Mat.mv, zoomM, Mat.one]
      fin_cases i <;> simp [zoom, D, ixt_zero, ixt_last]
    rw [Mat.mm_mv, e, smul_sub]; rfl

lemma runner_deriv :
    Ev (HasDerivAt runner ((J u).mv (target u) -
      acc earth (wall u) (walk u) (runner u)) u) := by
  have d : Ev ((jac patch (ax u)).det ≠ 0) := by dominance only [h.axis.gc.rank]
  evt [d, pull_earth, earth_met h.wall_near, h.axis.gc.uc_patch 2 le_top,
    h.focus.speed.uc.diff le_top] with d e m j a
  have walkd : HasDerivAt walk (pd 0 (pd 0 patch) (ax u)) u :=
    ((j.pd 0 (l := 1) (by decide)).diff le_rfl).along_time
  have ge : (J u).mv (fun i => christ G (ax u) i 0 0) =
      pd 0 (pd 0 patch) (ax u) + acc earth (wall u) (walk u) (walk u) := by
    funext i
    change MetricAt _ _ (patch (ax u)) at m
    simp only [Mat.mv, e, christ_pull m j d]
    exact jac_pullChrist _ d i 0 0
  have axw : (J u).mv (axis (X 4) 0) = walk u :=
    funext fun i => Mat.mv_axis_apply ..
  have sc : acc earth (wall u) (walk u) (runner u) =
      aim.a u • acc earth (wall u) (walk u) (walk u) :=
    funext fun i => Mat.bil_smul_right ..
  convert! a.hasDerivAt.smul walkd using 1
  simp only [target, accel, Mat.mv_add, Mat.mv_smul, axw, ge, sc, smul_add]; abel
end

/-! ## The incoming ray (continued through the bend, with no lens) -/

structure Light (g : ℋ Field) (t : ℋ ℝ) (z : ℋ Pose) : Prop where
  sound : SoundPose z
  adm : K.g.Adm (g (Ray.event t z))
  ok : Ev (Ray.Good g 0 t z)

structure Like (r : ℋ ℝ) (g : ℋ Field) (t : ℋ ℝ) (z : ℋ Pose)
    (h : ℋ Field) (s : ℋ ℝ) (w : ℋ Pose) : Prop where
  fst : Light g t z
  snd : Light h s w
  metric : K.g.Mates r (g (Ray.event t z)) (h (Ray.event s w))
  pose : K.g.Mates r z w

def tangent (g : Field) (t) (z) := Ray.event 1 (Ray.rhs g 0 t z)

variable {s t : ℋ ℝ} {g h : ℋ Field} {z w : ℋ Pose}

lemma Light.lo (a : Light g t z) : (1 : ℋ ℝ) ≲ ‖z.2‖ := .of_ordinary a.sound.lo
lemma Light.self (a : Light g t z) : Like 1 g t z g t z :=
  ⟨a, a, .refl a.adm.bd, .refl (.of_ordinary a.sound.bd)⟩

namespace Like
variable (a : Like r g t z h s w)
include a
lemma velocity : K.g.Mates r (Ray.velocity g 0 t z) (Ray.velocity h 0 s w) :=
  a.metric.vel a.fst.adm a.snd.adm a.pose.snd a.fst.lo a.snd.lo

lemma momentum : K.g.Mates r (Ray.momentum g 0 t z) (Ray.momentum h 0 s w) :=
  a.metric.cov a.fst.adm a.snd.adm a.pose.snd a.fst.lo a.snd.lo

lemma tick : K.g.Mates r (Ray.tick g 0 t z) (Ray.tick h 0 s w) :=
  a.metric.clock a.fst.adm a.snd.adm a.pose.snd a.fst.lo a.snd.lo

lemma slope : K.g.Mates r (tangent g t z) (tangent h s w) :=
  (a.tick.smul a.velocity).congr (a.fst.ok.mono fun p => p.base.symm)
    (a.snd.ok.mono fun p => p.base.symm)
end Like

lemma Light.velocity_mag (a : Light g t z) : K.Mag 0 (Ray.velocity g 0 t z 0) := by
  have b : (1 : ℋ ℝ) ≲ Ray.velocity g 0 t z 0 :=
    a.lo.trans (a.adm.lo_vel _).norm
  dominance only [b, a.self.velocity.left.coord 0]

section
variable [Cur]
/-- Incoming flight through bend, unturned. -/
def line (t) := Ray.flow host 0 design.start t design.z
def track (t) := Ray.event t (line t)
def speed (t) := tangent host t (line t)
def lvel (t) := Ray.velocity host 0 t (line t)
def lmom (t) := Ray.momentum host 0 t (line t)
def laff (t) := Ray.velocity sun 0 t (line t)
def k := design.F.tp 0
end

abbrev Close (t : ℋ ℝ) := tiny (t - design.t)
lemma here : Close design.t := by unfold Close; simp only [sub_self]; dominance

lemma incoming (t : ℋ ℝ) : Ev (Ray.Flows host 0 design.start t design.z) :=
  host_clear.flows _ _ pose0_sound

lemma line_deriv (t : ℋ ℝ) : Ev (HasDerivAt line (Ray.rhs host 0 t (line t)) t) :=
  (incoming t).mono fun d => d.hasDerivAt

lemma track_deriv (t : ℋ ℝ) : Ev (HasDerivAt track (speed t) t) := by
  evt [incoming t] with f
  let b := f.along (I := Set.univ)
  have d := b.base
  rw [one_mul, ← b.good.base] at d
  exact hasDerivWithinAt_univ.mp d

lemma laff_eq (t : ℋ ℝ) : Ev (laff t = (factor t)⁻¹ • lvel t) := by
  evt []
  change ((factor t • host (track t)).inv).mv (Ray.momentum sun 0 t (line t)) = _
  rw [Mat.inv_smul, sun, phys_momentum, Mat.smul_mv]; rfl

lemma laff_deriv (t : ℋ ℝ) : Ev (HasDerivAt laff
    (-acc sun (track t) (speed t) (laff t)) t) := by
  evt [incoming t] with f
  have b := f.along (I := Set.univ)
  have p : Ray.AlongAt sun 0 id line 1 Set.univ t := ⟨phys_good _ b.good, b.time, by
    rw [sun, phys_rhs]; exact b.phase⟩
  have d : HasDerivWithinAt laff (0 - (conn sun (track t)
      ((1 * Ray.tick sun 0 t (line t)) • Ray.velocity sun 0 t (line t))).mv
      (laff t)) Set.univ t := p.parallel
  have g : Ray.Good sun 0 t (line t) := p.good
  rw [one_mul, ← g.base, show Ray.rhs sun 0 t (line t) = _ from phys_rhs _, zero_sub] at d
  rw [acc_conn]
  exact hasDerivWithinAt_univ.mp d

namespace Close
variable (a : Close t)
include a

lemma short : Short (design.start, t, design.z) :=
  ⟨Dom.via (by unfold Close at a; dominance! only [a]) span_in, pose0_sound⟩

lemma light : Light host t (line t) :=
  ⟨host_clear.sound a.short, host_clear.admK _, (incoming t).mono fun d => d.good⟩

lemma like (b : Close s) (d : t - s ≲ r) : Like r host t (line t) host s (line s) := by
  have f : tiny (t - s) := by unfold Close at *; vdom [a, b]
  have e : (design.start, t, design.z) - (design.start, s, design.z) ≲ t - s := by
    change (design.start - design.start, t - s, design.z - design.z) ≲ _
    simp only [sub_self]
    exact Dom.prodMk (by dominance) (Dom.prodMk (by dominance) (by dominance))
  have m : K.g.Mates (t - s) (line t) (line s) := (host_clear.vary b.short f e).fst
  exact ⟨a.light, b.light, mates_one (dom_event d (m.diff.trans d))
    (fun x _ => Sym.of_ordinary (host_clear.low x)), m.mono d⟩

lemma near : Near (track t) := by
  have d : track t - Ray.event design.t approach ≲ t - design.t :=
    dom_event (by dominance) (a.like here (by dominance)).pose.diff
  exact (near_of bend_approach).close (by unfold Close at a; dominance only [a, d])

lemma speed_bd : speed t ≲ 1 := a.light.self.slope.left

lemma laff_bd : laff t ≲ 1 := by
  evrw [laff_eq t]; unfold lvel; dominance! only [factorMag a, a.light.self.velocity.left]
lemma laff_mag : K.Mag 0 (laff t 0) := by
  evrw [laff_eq t]; simp only [Pi.smul_apply, smul_eq_mul]
  unfold lvel; dominance! only [factorMag a, a.light.velocity_mag]
end Close

lemma speed_aff (t : ℋ ℝ) : Ev (laff t = laff t 0 • speed t) := by
  evt [incoming t] with f
  have g : Ray.Good sun 0 t (line t) := phys_good _ f.good
  have b : speed t = (laff t 0)⁻¹ • laff t := by
    have h := g.base
    rw [g.tick_eq, sun, phys_rhs] at h
    exact h
  rw [b, smul_smul, laff, mul_inv_cancel₀ g.velocity_pos.ne', one_smul]

/-! ## Coarse comparison with the design frame -/

lemma runner_in : K.g.Mates shutter (runner rin) k :=
  in_time.walk_match.congr (.all rfl) (by evt [V_in] with d; rw [d, Leg.frame_zero]; rfl)

lemma model_like : Like shutter host design.t approach model design.t (design.before model) :=
  ⟨here.light, ⟨before_sound, model_clear.admK _, model_clear.good _ before_sound⟩,
   field_match (by dominance) bend_approach, approach_match⟩

lemma lvel_in : K.g.Mates shutter (lvel design.t) k :=
  model_like.velocity.congr (.all rfl) (leg_ok.mono fun l => l.velocity.symm)

lemma aff_mate (a : Close t) : K.g.Mates (t - design.t) (laff t) (lvel design.t) :=
  (((factorM a).inv (by dominance only [factorMag a]) (by dominance)).smul
    (a.like here (by dominance)).velocity).congr
      ((laff_eq t).mono fun d => d.symm) (by evt []; simp [lvel])

lemma sun_good (t : ℋ ℝ) : Ev (Ray.Good sun 0 t (line t)) :=
  (incoming t).mono fun d => phys_good _ d.good

/-! ## Comparison up to the current turn fraction

`gap` is position error and affine velocity error (after subtracting
the turn polynomial), compared at the *same cylinder time*.
-/

def wt [Cur] (u : ℝ) := wall u 0
def gap [Cur] (u : ℝ) :=
  (wall u - track (wt u), runner u - laff (wt u) - kick u)

lemma wclose (h : OpenU u) : Close (wt u) := cap_time h.wall_near

/-- Matched entrance: exact event, velocities in the two nearly
identical physical metrics with identical spatial momentum. -/
lemma gap_in : gap rin ≲ hue := by
  obtain ⟨a, b⟩ := climates here.near
  have s := here.light
  have e : approach.2 ≲ 1 := (.of_ordinary s.sound.bd : approach ≲ 1).snd
  have d := ((earth_sun here.near).1.vel a b (.refl e) s.lo s.lo).diff
  have w : Ev (wall rin = track design.t) := entry_wall
  have t : Ev (wt rin = design.t) := by evt [w]; rw [wt, w]; rfl
  unfold gap
  evrw [t]
  refine Dom.prodMk (by evrw [w]; simp only [sub_self]; dominance) ?_
  refine Dom.sub ?_ ((kick_bd rin).trans (by dominance only [V_in]))
  refine (d.trans (by pay [])).congr ?_
  evt [walk_entry, w] with g h
  rw [runner, g, h]
  rfl

def stride [Cur] (u : ℝ) := walk u 0 • speed (wt u)
lemma stride_error (h : OpenU u)
    (d : runner u - laff (wt u) ≲ r) :
    walk u - stride u ≲ r := by
  have e : Ev (aim.a u • (walk u - stride u) =
      (runner u - laff (wt u)) -
      (runner u - laff (wt u)) 0 • speed (wt u)) := by
    evt [speed_aff (wt u)] with f
    rw [Pi.sub_apply, sub_smul, ← f, stride, runner, smul_sub, smul_smul]
    rw [Pi.smul_apply, smul_eq_mul]; abel
  dominance only [d, d.coord 0, (wclose h).speed_bd, e, h.speed]

def changeGap [Cur] (u : ℝ) :=
  (walk u - stride u,
   ((J u).mv (target u) - rise u) -
     (acc earth (wall u) (walk u) (runner u) -
      acc sun (track (wt u)) (stride u) (laff (wt u))))

lemma gap_deriv (h : OpenU u) : Ev (HasDerivAt gap (changeGap u) u) := by
  evt [h.wall_rate, runner_deriv h, track_deriv (wt u), laff_deriv (wt u)] with a b t l
  have d : HasDerivAt wt (walk u 0) u := hasDerivAt_pi.mp a 0
  unfold gap changeGap stride
  refine (a.sub (t.scomp u d)).prodMk ?_
  convert! (b.sub (l.scomp u d)).sub (kick_deriv u) using 1
  have e : acc sun (track (wt u)) (walk u 0 • speed (wt u)) (laff (wt u)) =
      walk u 0 • acc sun (track (wt u)) (speed (wt u)) (laff (wt u)) :=
    funext fun i => Mat.bil_smul_left ..
  rw [e, smul_neg]; abel

lemma changeGap_bd (h : OpenU u) (e : envelope u ≲ r) (d : gap u ≲ r) :
    changeGap u ≲ r := by
  have n := wclose h
  have a : K.g.Mates r (runner u) (laff (wt u)) :=
    ⟨runner_bd h, n.laff_bd,
      (d.snd.add ((kick_bd u).trans ((envelope_V u).trans e))).congr
        (.all (sub_add_cancel ..))⟩
  have b : K.g.Mates r (walk u) (stride u) :=
    ⟨h.walk_bd, ((h.walk_bd.coord 0).smul n.speed_bd).trans (by dominance),
      stride_error h a.diff⟩
  have c := medium h.wall_near n.near d.fst
    ((show ℓ ^ 2 ≲ hue by pay []).trans ((envelope_min u).trans e))
  exact b.diff.prodMk (((acceleration h).trans e).sub
    (.tuple fun i => ((c.coord i).bil b a).diff))

/-- Integrate up to `u` with budget fixed by the envelope there.
No Gronwall needed: absorb shutter length times maximum gap. -/
lemma gap_step (h : OpenU u) (le : Ev (rin ≤ u)) :
    gap u - gap rin ≲ envelope u * shutter := by
  have c : Ev (ContinuousOn gap (Set.uIcc rin u)) :=
    Ev.forall_imp.mpr fun _ d =>
      (gap_deriv (in_time.between h d)).mono fun p => p.continuousAt.continuousWithinAt
  obtain ⟨v, dv, mv⟩ := Ev.exists_and.mp (c.mono fun g =>
    isCompact_uIcc.exists_isMaxOn Set.nonempty_uIcc g.norm)
  have step (w : ℋ ℝ) (dw : Ev (w ∈ Set.uIcc rin u)) (r : ℋ ℝ)
      (e : envelope u ≲ r) (d : gap v ≲ r) :
      gap w - gap rin ≲ r * shutter := by
    refine (dom_interval (r := r) ?_).trans
      (by dominance only [in_time.span_diff (in_time.between h dw)])
    intro z dz
    have dz' : Ev (z ∈ Set.uIcc rin u) := by
      evt [dz, dw]
      exact Set.uIcc_subset_uIcc_left dw dz
    have n := in_time.between h dz'
    refine ⟨_, gap_deriv n, changeGap_bd n (Dom.trans (.of_le ?_) e) (d.mono_left ?_)⟩
    · evt [dz', le]
      rw [Set.uIcc_of_le le] at dz'
      have t : V z ≤ V u := Shutter.V_mono shutter_pos dz'.2
      have p : 0 ≤ V z := Shutter.V_nonneg shutter_pos _
      have q : 0 ≤ hue := Real.rpow_nonneg ell_pos.le _
      unfold envelope; price
    · evt [dz', mv]; exact mv dz'
  apply step u (.all Set.right_mem_uIcc) _ (by dominance)
  by_contra g
  have p : envelope u ≲ ‖gap v‖ := by dominance only [g]
  have d := step v dv _ p (by dominance)
  dominance only [g, d, shutter_small, gap_in, envelope_min u]

/-- Guide turn estimate at a requested scale. If `r` dominates
`hue` (much smaller than the angles of interest) and
`V(u) * shutter`, we control the displacement from free
and the affine-velocity expansion with errors at most `r`. -/
lemma wall_turn (h : OpenU u) (le : Ev (rin ≤ u))
    (small : hue ≲ r) (cost : V u * shutter ≲ r) :
    wall u - track (wt u) ≲ r ∧
    runner u - laff (wt u) - kick u ≲ r := by
  have e : envelope u * shutter ≲ r := by
    simp only [envelope, add_mul]
    dominance only [small, cost, shutter_small]
  have g : gap u ≲ r := by vdom [(gap_step h le).trans e, gap_in.trans small]
  exact ⟨g.fst, g.snd⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch
