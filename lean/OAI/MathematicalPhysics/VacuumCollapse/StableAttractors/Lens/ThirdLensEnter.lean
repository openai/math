module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensFollow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Aperture realization

Enter the core with launch data at the first cut; estimates up to
the final cut at aperture scale. Brightening via the clock will follow.

* `admit_sketch`: invert the left edge map = core-to-launch (IFT in
  normalized coordinates, using comparison with a known linear isomorphism).
* Then trace with prescribed launch: `Inside` and `Outside`
  (through core and on outer flights).
  `leg_shadows`: compare in particular the spatial part of ray variation
  at each time with the ideal response at a corresponding stage.
* `mimic`: both cut estimates and recentered aperture response.
* `Neighbor.stability`: output jets are insensitive to negligible changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom

noncomputable section
open scoped Dominance Est EvRW VDom

-- Throughout, keep lab assumptions uniform; not all sublemmas
-- require all estimates.

set_option linter.unusedSectionVars false

open scoped Accelerate

public section

section
open Ep Gauge Filter Topology

/-! ### Linear regularity -/

variable {E : Type} [NormedAddCommGroup E]

section
variable [NormedSpace ℝ E]

/-- Nondegenerate endomorphism (at unit scale). -/
@[expose] def Rank (A : ℋ (E →L[ℝ] E)) : Prop :=
  ∀ ⦃v : ℋ E⦄, K.Mag 0 v → K.Lo 0 (A v)

namespace Rank
variable {A : ℋ (E →L[ℝ] E)} (h : Rank A)
include h

lemma lower (v : ℋ E) : v ≲ ‖A v‖ := by
  by_cases d : Ev (v = 0)
  · dominance only [d]
  have d : Ev (v ≠ 0) := by vdom [d]
  have m : K.Mag 0 (‖v‖⁻¹ • v) := by dominance only [d]
  have a := h m
  simp only [map_smul] at a
  dominance only [d, a]

lemma inj : Ev (Function.Injective A) := by
  refine Ev.forall_iff.mpr fun x => Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun e => ?_
  have a := h.lower (x-y)
  simp only [map_sub] at a
  vdom [a, e]

variable [FiniteDimensional ℝ E]

lemma bij : Ev (Function.Bijective A) :=
  h.inj.mono fun i => ⟨i, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp i⟩

lemma regular :
    ∃ B : ℋ (E →L[ℝ] E), B ≲ 1 ∧ Ev (Function.LeftInverse B A ∧ Function.Injective B) := by
  have e : Ev (∃ B : E →L[ℝ] E, Function.LeftInverse B A ∧ Function.LeftInverse A B) := by
    evt [h.bij] with i
    let e := LinearEquiv.ofBijective A.toLinearMap i
    exact ⟨e.symm.toLinearMap.toContinuousLinearMap, e.symm_apply_apply, e.apply_symm_apply⟩
  obtain ⟨B, b⟩ := Ev.exists_iff.mp e
  refine ⟨B, .of_clm fun x dx => ?_, b.mono fun z => ⟨z.1, z.2.injective⟩⟩
  exact (h.lower (B x)).trans (by evrw [b.mono (fun z => z.2 x)]; dominance)

end Rank
end

/-! ### Helpers -/

lemma near_ev {x : ℋ E} {p : ℋ (E → Prop)} {r : ℋ ℝ} (hr : Ev (0 < r))
    (h : ∀ y : ℋ E, y-x ≲ r → Ev (p y)) :
    Ev (∀ᶠ y in 𝓝 x, p y) := by
  have a : Ev (∀ y, dist y x < r → p y) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun d => h y (.of_le (d.mono fun a =>
      by simpa only [dist_eq_norm] using a.le.trans (le_abs_self _)))
  evt [a, hr]
  filter_upwards [Metric.ball_mem_nhds x hr] using a

lemma near_small {x : ℋ E} (d : x ≲ 1) {p : ℋ (E → Prop)}
    (h : ∀ y : ℋ E, y ≲ 1 → Ev (p y)) :
    Ev (∀ᶠ y in 𝓝 x, p y) :=
  near_ev (r := 1) (by simp) fun y dy => h y (by dominance)

lemma iso_rates (a : ℝ) : Shot.rates a a = fun _ => a := by
  funext i; cases i <;> rfl

variable {z : ℋ Pose} {t : ℋ ℝ} {g : ℋ Field}

lemma fits_time (G : Gauge) (t c : ℋ ℝ) (z : ℋ Pose) :
    G.Fits ⊤ (Prod.mk t) z (fun _ => c) (fun _ => c) := by
  have h : G.Fits ⊤ (Prod.mk t) z (fun _ => c) (Shot.rates c c) :=
    (Fits.const t).prodMk Fits.id
  simpa only [iso_rates] using h

lemma SoundPose.mag (d : SoundPose z) : K.Mag 0 (Ray.freq z) :=
  Scale.Mag.len (by dominance only [d.bd.snd, d.lo])

lemma Traces.par_det_lo {s : ℋ ℝ}
    (h : Traces g s t z) (hs : K.g.Adm (g (Ray.event s z))) :
    K.Lo 0 (Ray.transport g 0 s t z).det := by
  have a := h.flows
  have b : K.g.Adm (g (Shot.pt g s (t, z))) :=
    ⟨a.mono (fun e => e.good.metric.eventually_temporal.self_of_nhds),
     by dominance only [h.temporal]⟩
  have lo := Scale.Bd.det_lo (Scale.Bd.zero_iff.mpr hs.inv)
    (hs.temporal.mono fun d => d.lorentz.det)
  have e : Ev ((g (Shot.pt g s (t, z))).det * (Ray.transport g 0 s t z).det ^ 2 =
      (g (Ray.event s z)).det) := by
    evt [h.flows] with w
    unfold Shot.pt Shot.pose; dsimp
    rw [← Mat.det_pull, w.transport_iso]
  dominance! only [e, lo, b.bd.det]

end

namespace Lab
open Ribbon Ep Filter Topology Gauge
variable [Epoch] [Ladder] [Lab] [Ready]

/-! ### Backwards entrance -/

variable {v w : ℋ Pose}

lemma backwards_rank : Rank backwards := by
  intro v hv
  have a : v ≲ ‖backwards v‖ := by
    have e := directions.mono fun a => a.2 v
    have d : backwards v ≲ ‖backwards v‖ := by dominance
    exact ((forwards_bd.clm_apply d).trans (by dominance)).congr e
  dominance! only [a, hv]

lemma depart_rank (d : v ≲ 1) : Rank (fderiv ℝ (edge .left) v) := by
  intro w hw
  have a := depart_sketch.D.mates d
  simp only [ContinuousLinearMap.fderiv] at a
  have b := a.apply (.refl (show w ≲ 1 from by dominance))
  pay! [backwards_rank hw, b.diff]

lemma enter_chart (d : v ≲ 1) : K.g.IsChart ⊤ (edge .left) v 1 shutter where
  order := le_top
  cost := by simp
  radius := by pay []
  strict := by pay []
  drift _ e := by
    simp only [inv_one]
    exact edge_drift _ (by pay [d, e])
  regular := (depart_rank d).regular

/-- Core state label from normalized launch offset. -/
@[expose] def admitPose [Cur] (w : Pose) := localInv (edge .left) (forwards w) w

lemma forwards_small (d : w ≲ 1) : forwards w ≲ 1 :=
  (forwards_bd.clm_apply d).trans (by dominance)

lemma forwards_err (d : w ≲ 1) :
    w - edge .left (forwards w) ≲ shutter := by
  have a := depart_sketch.err (forwards_small d)
  evrw [directions.mono fun e => e.1 w] at a
  exact a.switch

lemma admit_err (d : w ≲ 1) :
    admitPose w - forwards w ≲ shutter :=
  ((enter_chart (forwards_small d)).right_near (forwards_err d)).1

lemma admit_right (d : w ≲ 1) : Ev (edge .left (admitPose w) = w) :=
  ((enter_chart (forwards_small d)).right_near (forwards_err d)).2

lemma admit_sketch : Sketch admitPose (⇑forwards) := by
  refine ⟨⟨?_⟩, .linear forwards_bd, fun d => admit_err d⟩
  intro w dw
  have c := enter_chart (forwards_small dw)
  -- For inverse estimates freeze the local inversion center at `forwards w`;
  -- on small neighborhoods this does not change the actual inverse value.
  refine (((c.inv (forwards_err dw)).congr ?_).mono (by dominance)).sym
    (by pay [admit_err dw, forwards_small dw])
  apply near_ev (r := shutter) (by pay [])
  intro x e
  have dx : x ≲ 1 := by pay [e, dw]
  have z := forwards_bd.clm_apply e
  simp only [map_sub] at z
  have a := c.left ((admit_err dx).via (z.trans (by dominance)))
  evt [a, admit_right dx] with a b
  rw [b] at a
  exact a.symm

/-! ### The admitted-state coordinates -/

@[expose] section
variable [Cur]

def launch (w : Pose) := design.z + L • w
def normalize (z : Pose) := L⁻¹ • (z - design.z)

/-- State label from actual launch pose. -/
def enter := admitPose ∘ normalize

def openShot (q : Shot) : Shot := (q.1, enter q.2)

lemma scale_back (z) : launch (normalize z) = z := by
  simp [launch, normalize, L_pos.ne']

lemma scale_forth (w) : normalize (launch w) = w := by
  simp [launch, normalize, L_pos.ne']

lemma admit_launch (w) : enter (launch w) = admitPose w := by
  simp [enter, scale_forth]

end

lemma depart_admit (d : w ≲ 1) :
    Ev (depart (admitPose w) = launch w) := by
  evt [admit_right d] with a
  exact (scale_back _).symm.trans (congrArg launch a)

/-- Admissible actual launch. -/
structure Starts (z : ℋ Pose) : Prop where
  bd : normalize z ≲ 1

lemma starts_launch (d : w ≲ 1) : Starts (launch w) :=
  ⟨by simpa only [scale_forth]⟩

lemma starts0 : Starts design.z := by
  simpa only [launch, smul_zero, add_zero] using starts_launch (w := 0) (by dominance)

variable {z : ℋ Pose}

lemma Starts.shift (h : Starts z) (d : v-z ≲ L) : Starts v := by
  refine ⟨?_⟩
  have e : Ev (normalize v - normalize z = L⁻¹ • (v-z)) := by
    evt []; simp [normalize, ← smul_sub]
  pay [e, h.bd, d]

namespace Starts
variable (h : Starts z)
include h

lemma state : enter z ≲ 1 := admit_sketch.left.val h.bd

lemma identity : Ev (depart (enter z) = z) := by
  evt [depart_admit h.bd] with a
  exact a.trans (scale_back z)

lemma germ : Ev (depart ∘ enter =ᶠ[𝓝 z] id) :=
  near_ev (r := L) (by pay []) fun _ d => (h.shift d).identity

lemma norm_sym : K.g.Sym ⊤ normalize z (fun _ => L⁻¹) 1 := by
  have g : K.g.Fits ⊤ (fun z => z) z (fun _ => L⁻¹) (fun _ => L⁻¹) := Fits.id
  have f := (g.drift (by pay [])).sub (Drift.const design.z)
  exact ((f.map (L := L⁻¹ • ContinuousLinearMap.id ℝ Pose) (t := L⁻¹)
    (by est; pay [])).mono (by pay [])).sym h.bd

lemma symbol : K.g.Sym ⊤ enter z (fun _ => L⁻¹) 1 :=
  h.norm_sym.drift.fits_one.then_sym (admit_sketch.left.sym h.bd)

lemma fits (t T : ℋ ℝ) :
    K.g.Fits ⊤ openShot (t, z) (Shot.rates T L⁻¹) (Shot.rates T 1) := by
  have a : K.g.Fits ⊤ id (t, z) (Shot.rates T L⁻¹) (Shot.rates T L⁻¹) := Fits.id
  exact a.fst.prodMk ((a.snd.then_sym h.symbol).drift.fits_one)

lemma mild_open (t : ℋ ℝ) :
    K.g.Fits ⊤ openShot (t, z) (fun _ => L⁻¹) mild := by
  simpa only [iso_rates] using! h.fits t L⁻¹

end Starts

/-- Entrance Jacobian in aperture units. -/
@[expose] def aimIn [Cur] (z : Pose) := fderiv ℝ admitPose (normalize z)

lemma Starts.aim_match (h : Starts z) (d : v ≲ 1) :
    K.g.Mates shutter (aimIn z v) (forwards v) := by
  have a := (admit_sketch.D.mates h.bd).apply (.refl d)
  simpa only [ContinuousLinearMap.fderiv] using! a

lemma Starts.aim_D (h : Starts z) (v : ℋ Pose) :
    Ev (fderiv ℝ enter z v = L⁻¹ • aimIn z v) := by
  evt [admit_sketch.left.diff h.bd] with a
  have n : HasFDerivAt normalize (L⁻¹ • ContinuousLinearMap.id ℝ Pose) z :=
    ((hasFDerivAt_id z).sub_const design.z).const_smul L⁻¹
  rw [enter, (a.hasFDerivAt.comp z n).fderiv]
  simp [aimIn]

lemma Starts.launch_step (h : Starts z) (v : ℋ Pose) :
    Ev (fderiv ℝ depart (enter z) (L⁻¹ • aimIn z v) = v) := by
  evt [h.aim_D v, h.germ, (depart_pose h.state).uc.diff le_top, h.symbol.uc.diff le_top]
    with a b c d
  rw [← a, ← ContinuousLinearMap.comp_apply, ← fderiv_comp z c d, b.fderiv_eq]
  simp

/-! ### Aimed outer arcs -/

variable {i : Side} {t u : ℋ ℝ}

lemma Starts.route (h : Starts z)
    (F : ℋ (Shot → Shot)) (P : ℋ (Shot → Mat 4))
    (a : Ev (∀ᶠ p : Shot in 𝓝 (t, enter z), Send realG (design.start, depart p.2) (F p) (P p))) :
    Ev (∀ᶠ p : Shot in 𝓝 (t, z),
      Send realG (design.start, p.2) (F (openShot p)) (P (openShot p))) := by
  evt [a, (h.mild_open t).uc.continuous, h.germ] with a b c
  change ∀ᶠ p in 𝓝 (openShot (t, z)), _ at a
  filter_upwards [b.eventually a, continuousAt_snd.eventually c] with p hp cp
  dsimp [openShot] at hp
  dsimp at cp
  rwa [cp] at hp

/-- Target on an outer flight. -/
structure Outside (i : Side) (t : ℋ ℝ) (z : ℋ Pose) : Prop extends Starts z where
  outer : Outer i (enter z) t

lemma Starts.stop (h : Starts z) : Outside .right design.stop z :=
  ⟨h, outer_end .right h.state⟩

namespace Outside
variable (h : Outside i t z)
include h

lemma trip : Ev (Send realG (design.start, z) (t, reached i t (enter z))
    (viaOut i (t, enter z))) := by
  evt [h.outer.trip, h.toStarts.identity] with a b
  rwa [b] at a

lemma itinerary :
    Ev (∀ᶠ p : Shot in 𝓝 (t, z), Send realG (design.start, p.2)
      (p.1, (reach i (openShot p)).1) (viaOut i (openShot p))) :=
  h.toStarts.route (fun p => (p.1, (reach i p).1)) (viaOut i) h.outer.itinerary

lemma sound : SoundPose (Shot.pose realG design.start (t, z)) := by
  unfold Shot.pose
  dsimp
  evrw [h.trip.mono fun a => a.pose]
  exact host_clear.sound h.outer.short

lemma halo : Halo (Shot.pt realG design.start (t, z)) := by
  unfold Shot.pt Shot.pose
  dsimp
  evrw [h.trip.mono fun a => a.pose]
  exact h.outer.halo

lemma same : Ev (realG =ᶠ[𝓝 (Shot.pt realG design.start (t, z))] host) := by
  evt [h.outer.same, h.trip] with a b
  unfold Shot.pt Shot.pose
  dsimp
  rw [b.pose]
  exact a

lemma clear : ClearFlight realG design.start t z L⁻¹ where
  flows := h.trip.mono fun a => a.flow
  temporal := by dominance only [h.halo.adm.size]
  freq := h.sound.mag
  pose := by
    refine (((h.toStarts.mild_open t).then_drift h.outer.reach_pose).mono (by pay [])).congr ?_
    evt [h.itinerary] with a
    exact a.mono fun _ b => b.pose
  par := by
    refine ((h.toStarts.mild_open t).then_sym h.outer.via).congr ?_
    evt [h.itinerary] with a
    exact a.mono fun _ b => b.par
  metric := ((h.halo.cap.metric.mono (by pay [])).sym
    (.of_ordinary (host_clear.low _).val)).congr h.same

lemma cut_diff :
    H.Bd (-0.1)
      (realG (Shot.pt realG design.start (t, z)) - model (Shot.pt realG design.start (t, z))) := by
  evrw [h.same.mono fun s => s.self_of_nhds]
  pay [(sync.metric (Shot.pt realG design.start (t, z))).symm.diff]

lemma germ_pose : Ev (Ray.flow realG 0 design.start t =ᶠ[𝓝 z] reached i t ∘ enter) := by
  evt [h.itinerary] with a
  have d : ContinuousAt (Prod.mk t) z := by fun_prop
  exact (d.eventually a).mono fun _ b => b.pose

lemma pose_D (v : ℋ Pose) : Ev (fderiv ℝ (Ray.flow realG 0 design.start t) z v =
    fderiv ℝ (reached i t) (enter z) (L⁻¹ • aimIn z v)) := by
  evt [h.germ_pose, h.outer.reached_pose.uc.diff le_top,
    h.toStarts.symbol.uc.diff le_top, h.toStarts.aim_D v] with a b c d
  rw [a.fderiv_eq, fderiv_comp z b c, ContinuousLinearMap.comp_apply, d]

end Outside

/-- Comparison for whole subpower aperture; in `dx` we linearize at
`normalize z` rather than at zero as in `Leg.Shadows`. -/
structure Shadows (t : ℋ ℝ) (z : ℋ Pose) (s θ : ℋ ℝ) : Prop where
  stage : Ev (design.Stage s θ)
  gap : t - s ≲ shutter
  pose : K.g.Mates shutter (Ray.flow realG 0 design.start t z) (design.pose model s θ)
  par : K.g.Mates shutter (Ray.transport realG 0 design.start t z)
    (design.transport model s θ)
  map : Gentle (design.ap model txJ s θ)
  dx {v : ℋ Pose} : v ≲ 1 → K.g.Mates shutter
    (fderiv ℝ (Ray.flow realG 0 design.start t) z v).1
    (fderiv ℝ (design.ap model txJ s θ) (normalize z) v).1

-- Common last step, from landing derivative to aperture derivative.

lemma shadows_of {s θ : ℋ ℝ} (h : Starts z) (g : Gentle (landing θ s))
    (stage : Ev (design.Stage s θ)) (gap : t-s ≲ shutter)
    (pose : K.g.Mates shutter (Ray.flow realG 0 design.start t z) (design.pose model s θ))
    (par : K.g.Mates shutter (Ray.transport realG 0 design.start t z)
      (design.transport model s θ))
    (dx : ∀ v : ℋ Pose, aimIn z v ≲ 1 → K.g.Mates shutter
      (fderiv ℝ (Ray.flow realG 0 design.start t) z v).1
      (fderiv ℝ (landing θ s) (enter z) (aimIn z v)).1) :
    Shadows t z s θ := by
  refine ⟨stage, gap, pose, par, ?_, ?_⟩
  · evrw [aperture_eq θ s]
    exact (Gentle.linear forwards_bd).thenDo g
  · intro v dv
    have a := h.aim_match dv
    have b := admit_sketch.mates h.bd
    have c := (dx v a.left).trans ((g.D.mates b).apply a).fst
    refine c.congr (by simp) ?_
    evt [g.diff b.right, aperture_eq θ s] with d e
    rw [e, fderiv_comp _ d (by fun_prop)]
    simp

lemma Outside.shadows (h : Outside i t z) : Shadows t z (stamp i t) (fraction i) := by
  refine shadows_of h.toStarts h.outer.landing_gentle h.outer.stage h.outer.gap
    ?_ ?_ ?_
  · evrw [h.trip.mono fun a => a.pose]
    exact h.outer.shot.fst
  · evrw [h.trip.mono fun a => a.par]
    exact h.outer.par_match
  · intro v d
    evrw [h.pose_D v]
    exact (h.outer.landing_D d).fst

/-! ### Aimed interior arcs -/

/-- Target in the core, specified by corrected coordinate u. -/
structure Inside (u : ℋ ℝ) (z : ℋ Pose) : Prop extends Starts z where
  u : OpenU u

/-- Cylinder end time at a core target. -/
@[expose] def now [Cur] (q : Shot) := (emit (openShot q)).1

namespace Inside
variable (h : Inside u z)
include h

lemma core : Core (u, enter z) := ⟨h.u, h.toStarts.state⟩

lemma trip :
    Ev (Send realG (design.start, z) (emit (u, enter z)) (viaCore (u, enter z))) := by
  evt [h.core.trip, h.toStarts.identity] with a b
  rwa [b] at a

lemma itinerary :
    Ev (∀ᶠ p : Shot in 𝓝 (u, z), Send realG (design.start, p.2)
      (emit (openShot p)) (viaCore (openShot p))) :=
  h.toStarts.route emit viaCore h.core.itinerary

lemma halo : Halo (Shot.pt realG design.start (now (u, z), z)) := by
  unfold Shot.pt Shot.pose now openShot
  dsimp only
  evrw [h.trip.mono fun a => a.pose]
  simp_rw [emit_event]
  exact h.core.stepped.near.halo

lemma traces : Traces realG design.start (now (u, z)) z where
  flows := h.trip.mono fun a => a.flow
  temporal := by dominance only [h.halo.adm.size]
  freq := by
    unfold Shot.pose now openShot
    dsimp only
    evrw [h.trip.mono fun a => a.pose]
    exact h.core.stepped.display_sound.mag

-- Start with the variation in the core label that induces v at
-- launch. Propagate to target and resect (fix target cylinder time).

lemma pose_D (v : ℋ Pose) :
    Ev (fderiv ℝ (Ray.flow realG 0 design.start (now (u, z))) z v =
      crossing (u, enter z) (aimIn z v)) := by
  evt [h.core.itinerary, h.core.emit_uc.diff le_top,
    (depart_pose h.toStarts.state).uc.diff le_top, h.toStarts.identity,
    h.toStarts.launch_step v] with a b c e w
  have j : DifferentiableAt ℝ (Prod.mk u) (enter z) := by fun_prop
  have q := map_resect ((differentiableAt_const design.start).prodMk c)
    (b.comp _ j) a.self_of_nhds.flow
    ((j.continuousAt.eventually a).mono fun _ g => g.pose) (L⁻¹ • aimIn z v)
  rw [resect_fixed _ _ _ c, w, e] at q
  exact q

lemma shadows : Shadows (now (u, z)) z design.t (V u) := by
  have a := V_arc u
  refine shadows_of h.toStarts ?_ ?_ h.core.emit_time ?_ ?_ ?_
  · simp_rw [propagate_self]; exact a.gentle
  · evt [leg_ok] with l
    exact l.bend_stage ⟨Shutter.V_nonneg shutter_pos _, Shutter.V_le_one shutter_pos _⟩
  · unfold now openShot
    dsimp only
    evrw [h.trip.mono fun b => b.pose, leg_ok.mono fun l => l.live.pose_bend (V u)]
    exact h.core.stepped.pose_match
  · unfold now openShot
    dsimp only
    evrw [h.trip.mono fun b => b.par]
    exact h.core.par_bend
  · intro v d
    evrw [h.pose_D v]
    simp_rw [propagate_self]
    exact h.core.crossing_pos d

end Inside

/-! ### Tracking at every target -/

@[expose] def report (g : Field) (s t : ℝ) (z : Pose) := shoot g (s, t, z)

/-- Symbol bounds in launch pose, allowing cylinder target time
to tilt along the variation. For stability later. -/
def Tilt (t : ℋ ℝ) (z : ℋ Pose) : Prop :=
  ∃ T : ℋ (Pose → ℝ), Ev (T z = t) ∧
    K.g.Drift ⊤ T z (fun _ => L⁻¹) 1 ∧
    K.g.Drift ⊤ (fun y => report realG design.start (T y) y) z (fun _ => L⁻¹) 1

lemma Outside.slice (h : Outside i t z) :
    K.g.Drift ⊤ (report realG design.start t) z (fun _ => L⁻¹) 1 := by
  exact (fits_time _ _ _ _).then_drift ((h.clear.pose.mono (by pay [])).prodMk h.clear.par.drift)

lemma Outside.tilt (h : Outside i t z) : Tilt t z :=
  ⟨fun _ => t, by simp, Drift.const _, h.slice⟩

lemma Inside.tilt (h : Inside u z) : Tilt (now (u, z)) z := by
  have f := (Fits.const u (d := fun _ => fire)).prodMk h.toStarts.symbol.drift.fits_one
  have a := h.core.traj_drift.mono (show L ≲ 1 by pay [])
  refine ⟨fun y => now (u, y), by simp, f.then_drift (a.apply 0), ?_⟩
  have b := ((Drift.pi (fun i : Fin 3 => a.apply i.succ)).prodMk h.core.emit_cov.drift).prodMk
    h.core.via.drift
  refine (f.then_drift b).congr ?_
  evt [h.itinerary] with c
  exact ((show ContinuousAt (Prod.mk u) z by fun_prop).eventually c).mono fun _ d => d.report

/-- Observations at target. -/
structure Spot (t : ℋ ℝ) (z : ℋ Pose) : Prop extends Starts z where
  traces : Traces realG design.start t z
  halo : Halo (Shot.pt realG design.start (t, z))
  tilt : Tilt t z
  shadows : ∃ s θ : ℋ ℝ, Shadows t z s θ

lemma Starts.zones (h : Starts z) (ht : Ev (t ∈ Set.Icc design.start design.stop)) :
    (∃ u : ℋ ℝ, Inside u z ∧ Ev (|u| ≤ 7.5*shutter) ∧ Ev (now (u, z) = t)) ∨
    (∃ i, Outside i t z) := by
  rcases split_path h.state ht with ⟨u, b⟩ | ⟨i, a⟩
  · have e : Ev (|u| ≤ 7.5*shutter) := by
      evt [b]; simpa [rin, rout, Set.mem_Icc, abs_le] using b.1
    exact .inl ⟨u, ⟨h, 7.5, by norm_num, e⟩, e, b.mono fun a => a.2⟩
  · exact .inr ⟨i, h, a⟩

lemma Starts.spot (h : Starts z) (ht : Ev (t ∈ Set.Icc design.start design.stop)) :
    Spot t z := by
  rcases h.zones ht with ⟨u, a, _, e⟩ | ⟨_, a⟩
  · evrw [← e]
    exact ⟨h, a.traces, a.halo, a.tilt, _, _, a.shadows⟩
  · exact ⟨h, a.clear.toTraces, a.halo, a.tilt, _, _, a.shadows⟩

lemma leg_shadows (d : ¬ K.Lo 0 w) (ht : Ev (t ∈ Set.Icc design.start design.stop)) :
    ∃ s θ : ℋ ℝ, Leg.Shadows design realG model (launch w) t s θ := by
  have a := starts_launch (show w ≲ 1 from by dominance)
  obtain ⟨s, θ, h⟩ := (a.spot ht).shadows
  refine ⟨s, θ, h.stage, h.gap.switch, h.pose.diff, ?_⟩
  intro r v dv c
  let e : ℋ ℝ := ‖w‖ + ‖r-v‖
  have k : ¬ K.Lo 0 e := by unfold e; vdom [d, c]
  have m : K.g.Mates e w 0 := by
    unfold e
    constructor <;> vdom [d]
  have n : K.g.Mates e r v := by
    unfold e
    constructor <;> vdom [dv, c]
  have b := (h.dx n.left).diff
  simp only [scale_forth] at b
  have f := ((h.map.D.mates m).apply n).fst.diff
  vdom! [k, b, f, shutter_small]

lemma Starts.away (h : Starts z) (ht : Ev (t ∈ Set.Icc design.start design.stop))
    (d : K.Lo 0 (t-design.t)) : ∃ i, Outside i t z := by
  refine (h.zones ht).resolve_left ?_
  rintro ⟨u, a, _, e⟩
  have b : now (u, z)-design.t ≲ shutter := a.core.emit_time
  evrw [e] at b
  pay [d, b]

/-! ### Output aperture comparison -/

lemma Starts.final (h : Starts z) : Shadows design.stop z design.stop 1 := by
  have a := h.stop.shadows
  have e : Ev (stamp .right design.stop = design.stop) := stamp_end .right
  evrw [e] at a
  exact a

/-- Output pose in aperture units (origin: output from core label zero). -/
@[expose] def journey [Cur] := edge .right ∘ admitPose

lemma journey_sketch : Sketch journey (design.apOut model txJ) := by
  unfold Leg.apOut
  evrw [aperture_eq 1 design.stop]
  exact admit_sketch.thenDo (edge_sketch .right)

lemma journey_real (d : w ≲ 1) :
    Ev (journey w =
      L⁻¹ • (design.realOut realG (launch w) - anchor .right)) := by
  evt [(starts_launch d).stop.trip] with a
  unfold Leg.realOut
  rw [a.pose, admit_launch]
  rfl

lemma ap_real (d : w ≲ 1) :
    Ev (design.realAp realG L w = journey w - journey 0) := by
  evt [journey_real d, journey_real (w := 0) (by dominance)] with a b
  rw [a, b, ← smul_sub]
  simp [launch, Leg.realAp]

/-- Output estimates, recentering at actual output of design launch. -/
lemma mimic : Leg.Mimic design realG model L where
  clear dv := (starts_launch (by dominance)).stop.clear
  out := starts0.final.pose.diff
  par dv := (starts_launch (by dominance)).final.par.diff
  stop_metric := starts0.stop.cut_diff
  start_metric := by
    have h : Outside .left design.start design.z := ⟨starts0, outer_end .left starts0.state⟩
    simpa [Shot.pt, Shot.pose, Ray.flow_self] using h.cut_diff
  ap {v} dv := by
    have d : v ≲ 1 := by dominance
    have a := journey_sketch.err (x := 0) (by dominance)
    simp only [Leg.apOut, Leg.ap_zero, sub_zero] at a
    refine ((journey_sketch.sym d).sub (Sym.const a)).congr ?_
    refine near_small d fun y dy => ?_
    evt [ap_real dy] with e
    rw [Pi.sub_apply, e]
    abel

lemma aperture_gentle : Gentle (design.realAp realG L) := by
  refine ⟨fun {x} d => ?_⟩
  have a := mimic.ap (show K.Bd 0 x from by dominance)
  have b := journey_sketch.right.sym d
  simpa using ((a.mono (by pay [])).add b)

end Lab
end

/-! ## Stability between indistinguishable settings

Propagate the second trajectory back to launch via the first
flow. As long as this pulled-back packet stays in a smaller aperture,
its derivative is negligible (even after inverse Jacobian losses).
Hence it stays there and we obtain stability all the way across.
-/

namespace Lab
open Extensions
open Ribbon Ep _root_.Filter Topology Gauge

variable {z v w : ℋ Pose} {t : ℋ ℝ}

/-! ### Comparing generators

With moderate input metric derivatives and negligible discrepancies.
Use `Mates` again by boosting (auxiliary bigger scale).
-/

structure Cell (g : ℋ Field) (t : ℋ ℝ) (z : ℋ Pose) : Prop where
  good : Ev (Ray.Good g 0 t z)
  adm : K.g.Adm (g (Ray.event t z))
  d : K.Modt (fderiv ℝ g (Ray.event t z))
  freq : K.Mag 0 (Ray.freq z)

variable {g g' : ℋ Field}

namespace Cell

variable {B : Scale} (h : Cell g t z) (big : B.Bd 0 K.val)
include h big

omit h in
lemma boost {E : Type} [Norm E] {x : ℋ E} (d : K.Modt x) :
    B.g.Dom x 1 := Scale.Bd.zero_iff.mp (d.boost big)

lemma adm' : B.g.Adm (g (Ray.event t z)) :=
  ⟨h.adm.temporal, boost big (by dominance only [h.adm.size])⟩

lemma mom : B.Mag 0 z.2 := by
  have a : K.Mag 0 z.2 := Scale.Mag.of_len h.freq
  have ne : Ev (z.2 ≠ 0) := by dominance only [a]
  have b := boost (x := z.2) big (by dominance only [a])
  have c := boost (x := ‖z.2‖⁻¹) big (by dominance only [a])
  dominance only [ne, b, c]

lemma rate (h' : Cell g' t z)
    (g0 : B.g.Dom (g (Ray.event t z) - g' (Ray.event t z)) B.val⁻¹)
    (g1 : B.g.Dom (fderiv ℝ g (Ray.event t z) -
      fderiv ℝ g' (Ray.event t z)) B.val⁻¹) :
    B.g.Mates B.val⁻¹ (rateRay g t z) (rateRay g' t z) := by
  have p := h.mom big
  have a := h.adm' big
  have b := h'.adm' big
  have m := Mates.mk a.bd b.bd g0
  have i := m.inv_adm a b
  have d := Mates.mk (boost big h.d) (boost big h'.d) g1
  have r : B.g.Mates B.val⁻¹ (Ray.rhs g 0 t z) (Ray.rhs g' 0 t z) := by
    evrw [h.good.mono Ray.Good.rhs_eq, h'.good.mono Ray.Good.rhs_eq]
    simp only [Pi.zero_apply, Nat.reduceAdd, fderiv_zero]
    exact m.rhsJet a b (.refl (by dominance only [p]))
      (by dominance only [p]) (by dominance only [p]) d
  unfold rateRay conn christ pd Ray.event
  simp only [div_eq_mul_inv]
  unfold Ray.event at i d
  est

omit big

lemma rate_modt : K.Modt (rateRay g t z) :=
  Scale.modt_iff.mpr fun _ c =>
    Scale.Bd.zero_iff.mpr (h.rate c h (.self_pair _) (.self_pair _)).left

lemma rate_negl (h' : Cell g' t z)
    (g0 : K.Negl (g (Ray.event t z) - g' (Ray.event t z)))
    (g1 : K.Negl (fderiv ℝ g (Ray.event t z) - fderiv ℝ g' (Ray.event t z))) :
    K.Negl (rateRay g t z - rateRay g' t z) := by
  let tot : ℋ ℝ := ‖g (Ray.event t z) - g' (Ray.event t z)‖ +
    ‖fderiv ℝ g (Ray.event t z) - fderiv ℝ g' (Ray.event t z)‖
  obtain ⟨C, c, hc⟩ := K.exists_bigger_negl (fun _ : Unit => tot)
    (by intro; unfold tot; dominance only [g0, g1])
  unfold tot at hc
  have d := (h.rate c h' (by dominance only [hc ()]) (by dominance only [hc ()])).diff
  exact Scale.Negl.of_boost (a := -1) c (by dominance only [d]) (by norm_num)

end Cell

/-! ### Bounds for fixed-time variation along each admitted ray -/

lemma report_diff {g : Field} {s t : ℝ} {z : Pose} (h : Ray.Flows g 0 s t z) :
    DifferentiableAt ℝ (fun p : Shot => shoot g (s, p)) (t, z) :=
  ((h.reg.diff le_rfl).prodMk (h.transport_reg.diff le_rfl)).comp
    (f := Prod.mk s) _ (by fun_prop)

def act (sensor : Report) (P : Mat 4) : Report :=
  (sensor.1, sensor.2.mm P)

def speed (g : Field) (t : ℝ) (q : Report) := act (rateRay g t q.1) q.2

lemma report.slice_diff {g : Field} {s t : ℝ} {z : Pose} (h : Ray.Flows g 0 s t z) :
    DifferentiableAt ℝ (report g s t) z :=
  (report_diff h).comp (f := Prod.mk t) _ (by fun_prop)

lemma report.D {g : Field} {s t : ℝ} {z : Pose} (h : Ray.Flows g 0 s t z)
    (a : ℝ) (v : Pose) :
    fderiv ℝ (fun p : Shot => shoot g (s, p)) (t, z) (a, v) =
      a • speed g t (report g s t z) + fderiv ℝ (report g s t) z v := by
  rw [fderiv_split (report_diff h), (shoot_rate h).hasFDerivAt.fderiv]
  rfl

lemma dom_act {q : ℋ Report} {P : ℋ (Mat 4)} {r : ℋ ℝ}
    (h : q ≲ r) (b : P ≲ 1) : act q P ≲ r :=
  h.fst.prodMk ((h.snd.mm b).trans (by dominance))

lemma negl_act {q : ℋ Report} {P : ℋ (Mat 4)} (h : K.Negl q) (b : P ≲ 1) :
    K.Negl (act q P) :=
  fun r => Scale.Bd.of_dom (dom_act (h r).dom b)

lemma negl_split {q : ℋ Report} (h : K.Negl q) : K.Negl q.1 ∧ K.Negl q.2 :=
  ⟨fun r => Scale.Bd.of_dom (h r).dom.fst, fun r => Scale.Bd.of_dom (h r).dom.snd⟩

lemma negl_act_id {q r : ℋ Report} {P : ℋ (Mat 4)}
    (b : r ≲ 1) (d : K.Negl (q-r)) (p : K.Negl (P - Mat.one 4)) :
    K.Negl (act q P - r) := by
  have e : K.Negl (act q P - q) := by
    intro s
    apply Scale.Bd.of_dom
    apply Dom.prodMk _ _
    · exact Dom.self_pair q.1
    · have a : q ≲ 1 := by dominance
      simpa [act, Mat.mm_sub] using! a.snd.mm (p s).dom
  vdom [e, d]

local notation "readout" => report realG design.start

section
variable [Epoch] [Ladder] [Lab] [Ready]

namespace Spot
variable (h : Spot t z)
include h

lemma bounded : readout t z ≲ 1 := by
  obtain ⟨_, _, s⟩ := h.shadows
  exact s.pose.left.prodMk s.par.left

lemma par : Ray.transport realG 0 design.start t z ≲ 1 := h.bounded.snd

lemma cell : Cell realG t (readout t z).1 where
  good := h.traces.flows.mono fun a => a.good
  adm := h.halo.adm
  d := by
    have d := (Ready.env h.halo).actual.drift.d1 le_top
    change K.Modt (fderiv ℝ realG (Shot.pt realG design.start (t, z)))
    pay! [d]
  freq := h.traces.freq

lemma speed_modt : K.Modt (speed realG t (readout t z)) := by
  have d := dom_act (q := rateRay realG t (readout t z).1)
    Dom.self_norm h.bounded.snd
  unfold speed
  dominance only [d, h.cell.rate_modt]

lemma par_inv :
    (Ray.transport realG 0 design.start t z).inv ≲ 1 := by
  apply inv_bd h.par (h.traces.par_det_lo ?_)
  simpa only [Shot.pt, Shot.pose, Ray.flow_self] using
    (h.toStarts.spot (leg_ok.mono fun d => d.start_stage.1)).halo.adm

-- Differentiate on the tilted section and resect.

lemma D_dom (v : ℋ Pose) :
    fderiv ℝ (readout t) z v ≲
      L⁻¹ * ‖v‖ * max 1 ‖speed realG t (readout t z)‖ := by
  obtain ⟨T, b, c, d⟩ := h.tilt
  have e : Ev (fderiv ℝ (readout t) z v =
      fderiv ℝ (fun y => readout (T y) y) z v -
      fderiv ℝ T z v • speed realG t (readout t z)) := by
    evt [b, c.uc.diff le_top, d.uc.diff le_top, h.traces.flows] with b dc dd a
    rw [← b] at a ⊢
    have j := (report_diff a).along_path
      ((dc.along_line v).prodMk (hasDerivAt_affine z v 0)) (by simp)
    rw [report.D a] at j
    exact eq_sub_iff_add_eq'.mpr (j.unique (dd.along_line v))
  have f := (c.d1 le_top).clm_apply (Dom.self_norm (x := v))
  have g := (d.d1 le_top).clm_apply (Dom.self_norm (x := v))
  evrw [e]
  pay! [f, g]

lemma D_negl (dv : K.Negl v) :
    K.Negl (fderiv ℝ (readout t) z v) := by
  pay [h.D_dom v, h.speed_modt, dv]

lemma omega (v w : ℋ Pose) :
    Ev (Ray.omega (fderiv ℝ (readout t) z v).1
      (fderiv ℝ (readout t) z w).1 = Ray.omega v w) := by
  evt [h.traces.flows] with a
  have d := (report.slice_diff a).hasFDerivAt.fst.fderiv
  have e := a.symplectic v w
  change fderiv ℝ (Ray.flow realG 0 design.start t) z = _ at d
  rw [d] at e
  exact e

-- Inverse linearization preserves negligible errors by symplecticity.

lemma tiny_of_pose (d : K.Negl (fderiv ℝ (readout t) z v).1) :
    K.Negl v := by
  have a (u : Pose) : K.Negl (Ray.omega u v) := by
    have x := h.D_dom u
    have y : (fderiv ℝ (readout t) z v).1 ≲
        ‖(fderiv ℝ (readout t) z v).1‖ := Dom.self_norm
    evrw [← h.omega u v]
    unfold Ray.omega Ray.taut
    pay! [x.fst.snd.dot y.fst, y.snd.dot x.fst.fst, h.speed_modt, d]
  have b (j : Fin 3) : K.Negl (v.1 j) := by
    simpa [Ray.omega, Ray.taut] using a (0, Pi.single j 1)
  have c (j : Fin 3) : K.Negl (-v.2 j) := by
    simpa [Ray.omega, Ray.taut] using a (Pi.single j 1, 0)
  intro r
  apply Scale.Bd.of_dom
  apply Dom.prodMk _ _
  · exact Dom.tuple fun j => (b j r).dom
  · exact Dom.tuple fun j => by dominance! only [c j]

lemma tiny_of_packet (v : ℋ Report) {P : ℋ (Mat 4)}
    (b : P ≲ 1)
    (n : K.Negl (let d := fderiv ℝ (readout t) z v.1
      (d.1, d.2.mm P + (readout t z).2.mm v.2))) :
    K.Negl v := by
  obtain ⟨u, dp⟩ := negl_split n
  have a := h.tiny_of_pose (v := v.1) u
  have d := (negl_split (negl_act (h.D_negl a) b)).2
  have r : K.Negl ((Ray.transport realG 0 design.start t z).mm v.2) :=
    (dp.sub d).congr (by simp [act, report, shoot])
  have q : K.Negl v.2 := by
    intro s
    refine Scale.Bd.of_dom (((h.par_inv.mm (r s).dom).trans (by dominance)).congr ?_)
    evt [h.traces.flows] with e
    rw [← Mat.mm_assoc, Mat.inv_mm_self e.transport_det_pos.ne', Mat.one_mm]
  exact fun s => Scale.Bd.of_dom ((a s).dom.prodMk (q s).dom)

end Spot
end

/-! ### Pulling back a nearby metric trajectory -/

section

-- Pull back pose AND transport from second trajectory to launch,
-- using first flow. For the undo trajectory, time runs forward
-- in the second metric then backward in the first.

def undoReport (g g' : Field) (s : ℝ) (z' : Pose) (t : ℝ) :=
  carry g s (t, report g' s t z')

variable {g0 g1 : Field} {s τ : ℝ} {x : Pose} {c : ℝ}
variable (h : Ray.Regular g0 c) (a : Ray.Flows g1 0 s τ x)
include h a

lemma undo_flow :
    Ray.Flows g0 0 τ s (report g1 s τ x).1 :=
  h.flows _ _ a.good.snd_ne

lemma undo_eq : act (report g0 s τ (undoReport g0 g1 s x τ).1)
    (undoReport g0 g1 s x τ).2 = report g1 s τ x := by
  have f := undo_flow h a
  unfold undoReport carry act
  apply Prod.ext f.flow_symm
  exact (Mat.mm_assoc ..).symm.trans (by
    exact (congrArg (fun P => P.mm (report g1 s τ x).2)
      (f.transport_trans f.symm)).trans (by rw [Ray.transport_self, Mat.one_mm]))

lemma undo_diff : DifferentiableAt ℝ (undoReport g0 g1 s x) τ := by
  have p : CAt 1 (fun t => report g1 s t x) τ :=
    (a.reg.prodMk a.transport_reg).comp (f := fun t => (s, t, x)) τ (by fun_prop)
  have f := undo_flow h a
  have q := (f.reg.prodMk f.transport_reg).comp (f := fun t => (t, s, (report g1 s t x).1))
    τ (by exact contDiffAt_id.prodMk (contDiffAt_const.prodMk p.fst))
  exact CAt.diff (q.fst.prodMk (CAt.mm q.snd p.snd)) le_rfl

-- Differentiate `undo_eq` varying τ: the launch variation rate
-- pushed forward equals the discrepancy in generators.

lemma undo_rate :
    let w := undoReport g0 g1 s x
    let y := report g0 s τ (w τ).1
    let v := deriv w τ
    let d := fderiv ℝ (report g0 s τ) (w τ).1 v.1
    (d.1, d.2.mm (w τ).2 + y.2.mm v.2) =
      act (rateRay g1 τ y.1 - rateRay g0 τ y.1) (y.2.mm (w τ).2) := by
  intro w y v d
  have dw : HasDerivAt w v τ := (undo_diff h a).hasDerivAt
  have f : Ray.Flows g0 0 s τ (w τ).1 := (undo_flow h a).symm
  have b : HasDerivAt (fun t => report g0 s t (w t).1) (speed g0 τ y + d) τ := by
    have path := (hasDerivAt_id' τ).prodMk dw.fst_val
    have r := (report_diff f).along_path path rfl
    rw [report.D f, one_smul] at r
    exact r
  have z : HasDerivAt (fun t => act (report g0 s t (w t).1) (w t).2)
      ((speed g0 τ y+d).1, (speed g0 τ y+d).2.mm (w τ).2 + y.2.mm v.2) τ :=
    HasDerivAt.prodMk b.fst_val (mm_D b.snd_val dw.snd_val)
  have e : ∀ᶠ t in 𝓝 τ, act (report g0 s t (w t).1) (w t).2 = report g1 s t x :=
    ((show ContinuousAt (fun t => (s, t, x)) τ by fun_prop).eventually a.eventually).mono
      fun _ c => undo_eq h c
  have u := z.unique ((shoot_rate a).congr_of_eventuallyEq e)
  change _ = speed g1 τ (report g1 s τ x) at u
  rw [← e.self_of_nhds] at u
  simp only [speed, act, Prod.fst_add, Prod.snd_add, Mat.add_mm, Mat.mm_assoc, add_assoc,
    Prod.mk.injEq] at u
  simp only [act, Prod.fst_sub, Prod.snd_sub, Mat.sub_mm, Prod.mk.injEq]
  exact ⟨eq_sub_iff_add_eq'.mpr u.1, eq_sub_iff_add_eq'.mpr u.2⟩

end

variable [Epoch] [Ladder] [Lab] [Ready]

/-- Neighboring metric: negligible changes in value and first
derivative on the halo. Require global rays in the original one. -/
public structure Neighbor (g : ℋ Field) : Prop where
  global : Ev (∃ c, Ray.Regular realG c)
  close {x : ℋ (X 4)} : Halo x →
    K.g.Adm (g x) ∧ K.Negl (g x - realG x) ∧ K.Negl (fderiv ℝ g x - fderiv ℝ realG x)

def undo [Cur] (g : Field) (z : Pose) := undoReport realG g design.start z

lemma Spot.tiny_rate (h : Spot t z) (n : Neighbor g)
    (a : Ev (Ray.Good g 0 t (readout t z).1)) :
    K.Negl (rateRay g t (readout t z).1 - rateRay realG t (readout t z).1) := by
  have b : Halo (Ray.event t (readout t z).1) := h.halo
  have d : K.Modt (fderiv ℝ realG (Ray.event t (readout t z).1)) := h.cell.d
  obtain ⟨adm, val, D⟩ := n.close b
  have c : Cell g t (readout t z).1 :=
    ⟨a, adm, by dominance! only [D, d], h.cell.freq⟩
  exact c.rate_negl h.cell val D

namespace Neighbor
variable (n : Neighbor g) (a : Ev (Ray.Flows g 0 design.start t z))
include n a

lemma diff : Ev (DifferentiableAt ℝ (undo g z) t) := by
  evt [n.global, a] with b a
  exact undo_diff b.choose_spec a

lemma eq : Ev (act (readout t (undo g z t).1) (undo g z t).2 =
    report g design.start t z) := by
  evt [n.global, a] with b a
  exact undo_eq b.choose_spec a

lemma good : Ev (Ray.Good g 0 t (readout t (undo g z t).1).1) := by
  evt [n.eq a, a] with e a
  change Ray.Good g 0 t (act (readout t _) (undo g z t).2).1
  rw [e]
  exact a.good

lemma tiny (h : Spot t (undo g z t).1) (d : (undo g z t).2 ≲ 1) :
    K.Negl (deriv (undo g z) t) := by
  apply h.tiny_of_packet _ d
  have b : (readout t (undo g z t).1).2.mm (undo g z t).2 ≲ 1 :=
    (h.bounded.snd.mm d).trans (by dominance)
  refine (negl_act (h.tiny_rate n (n.good a)) b).congr ?_
  evt [n.global, a] with c a
  exact (undo_rate c.choose_spec a).symm

end Neighbor

omit [Epoch] [Lab] [Ladder] [Ready] in
lemma thin_fence {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b r : ℋ ℝ} {f : ℋ (ℝ → E)} {z : ℋ E} (ord : Ev (a ≤ b)) (init : Ev (‖f a - z‖ ≤ r))
    (step : ∀ x : ℋ ℝ, Ev (x ∈ Set.Icc a b) → Ev (DifferentiableAt ℝ f x ∧
      (‖f x - z‖ = r*(x-a+1) → ‖deriv f x‖ < r))) :
    Ev (‖f b - z‖ ≤ r*(b-a+1)) := by
  have s : Ev (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x ∧
      (‖f x - z‖ = r*(x-a+1) → ‖deriv f x‖ < r)) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr (step x)
  evt [ord, init, s]
  exact image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun x => f x - z)
    (B := fun x => r*(x-a+1)) (B' := fun _ => r)
    (fun x h => ((s x h).1.continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun x h => ((s x (Set.Ico_subset_Icc_self h)).1.hasDerivAt.sub_const z).hasDerivWithinAt)
    (by simpa using init)
    (fun x => by simpa using ((((hasDerivAt_id' x).sub_const a).add_const 1).const_mul r))
    (fun x h => (s x (Set.Ico_subset_Icc_self h)).2)
    ⟨ord, le_rfl⟩

omit [Ladder] [Ready] in
lemma undo_start [Cur] (g : Field) (z : Pose) :
    undo g z design.start = (z, Mat.one 4) := by
  simp [undo, undoReport, carry, report, shoot_self]

lemma times : Ev (design.start ≤ design.stop) :=
  leg_ok.mono fun h => h.start_stage.1.2

-- Fence from the negligible derivative. Arbitrarily small power
-- slope, within L aperture along the boundary.

lemma Neighbor.small (n : Neighbor g) (h : Starts z) (d : K.Negl (w-z))
    (f : Ev (Ray.Flows g 0 design.start design.stop w)) :
    K.Negl (undo g w design.stop - (z, Mat.one 4)) := by
  intro s
  let r : ℋ ℝ := K.val ^ min s 0 * L
  have e : Ev (‖undo g w design.stop - (z, Mat.one 4)‖ ≤ r*(design.stop-design.start+1)) := by
    apply thin_fence times
    · simp only [undo_start, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_left (norm_nonneg _)]
      unfold r
      pay [d]
    intro x p
    have a : Ev (Ray.Flows g 0 design.start x w) := by
      evt [f, p]; exact f.mono (Set.Icc_subset_uIcc p)
    refine Ev.and_iff.mpr ⟨n.diff a, Ev.imp_iff.mpr fun b => ?_⟩
    have t : x-design.start ≲ 1 := by vdom [p, Ready.span]
    have y : undo g w x - (z, Mat.one 4) ≲ L := by
      unfold r at b
      pay [b, t]
    have u : (undo g w x).2 - Mat.one 4 ≲ L := y.snd
    unfold r
    have v := n.tiny a ((h.shift y.fst).spot p) (by pay [u])
    pay! [v]
  unfold r at e
  pay [e, Ready.span]

/-! ### The output comparison for paired settings -/

lemma Starts.end_diff (h : Starts z) (d : K.Negl (w-z)) :
    K.Negl (readout design.stop w - readout design.stop z) := by
  -- D via ClearFlight slice
  have a : readout design.stop w - readout design.stop z ≲
      L⁻¹ * ‖w-z‖ := by
    apply dom_diff Dom.self_norm
    intro y b
    have q := (h.shift (show y-z ≲ L by pay [d, b])).stop.slice
    exact ⟨q.uc.diff le_top, by simpa only [one_mul] using q.d1 le_top⟩
  pay [a, d]

lemma Neighbor.compare (n : Neighbor g)
    (h : Starts z) (d : K.Negl (w-z))
    (f : Ev (Ray.Flows g 0 design.start design.stop w)) :
    K.Negl (report g design.start design.stop w - readout design.stop z) := by
  obtain ⟨b, p⟩ := negl_split (n.small h d f)
  evrw [← n.eq f]
  exact negl_act_id (h.spot (times.mono fun e => ⟨e, le_rfl⟩)).bounded (h.end_diff b) p

omit [Epoch] [Lab] [Ladder] [Ready] in
lemma jets_negl {f g : ℋ (Pose → Pose)} (hf : Gentle f) (hg : Gentle g)
    (val : ∀ x : ℋ Pose, x ≲ 1 → K.Negl (f x - g x))
    (d : v ≲ 1) (p) : K.Negl (pds p f v - pds p g v) := by
  intro r
  have s := renew_small (f := fun y => f y-g y) d
    (fun _ e => (hf.sym e).sub (hg.sym e)) (fun y e => (val y e r).dom) (-r) (by dominance)
  refine Scale.Bd.of_dom ?_
  have x := s.bound p le_top
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at x
  refine x.congr ?_
  evt [(hf.sym d).uc p.length le_top, (hg.sym d).uc p.length le_top] with a b
  exact pds_sub p a b

/-- Stability comparing to a neighbor, given same cuts, launch poses
negligibly close and appropriate estimates on their leg too. -/
public lemma Neighbor.stability (n : Neighbor g) {l : ℋ Leg}
    (start : Ev (design.start = l.start)) (stop : Ev (design.stop = l.stop))
    (d : K.Negl (design.z - l.z))
    (m : Leg.Mimic l g model L) (a : Gentle (l.realAp g L)) :
    Leg.Indistinguishable design l realG g L := by
  have q (x : ℋ Pose) (b : x ≲ 1) :
      K.Negl ((design.realOut realG (launch x), design.realPar realG (launch x)) -
        (l.realOut g (l.z+L • x), l.realPar g (l.z+L • x))) := by
    have dx : K.Negl ((l.z + L • x)-launch x) := by unfold launch; vdom [d]
    have f := (m.clear (Scale.Bd.zero_iff.mpr b)).flows
    evrw [← start, ← stop] at f
    have c := (n.compare (starts_launch b) dx f).neg
    simp only [neg_sub] at c
    unfold Leg.realOut Leg.realPar
    evrw [← start, ← stop]
    exact c
  have t := q 0 (by dominance)
  simp only [launch, smul_zero, add_zero] at t
  obtain ⟨out, par⟩ := negl_split t
  refine ⟨out, par, ?_⟩
  intro v w dv
  refine jets_negl aperture_gentle a ?_ (Scale.Bd.zero_iff.mp dv) _
  intro x b
  have c := (negl_split (q x b)).1.sub out
  simp only [Prod.fst_sub, launch] at c
  unfold Leg.realAp
  simp only [← smul_sub]
  conv => arg 2; ext; rw [sub_sub_sub_comm]
  pay! [c]

end Lab

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
