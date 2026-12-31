module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensKick
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdLensMates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdTuneFlight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Outer comparisons

Continuing `Bundle`.
ELens.9. Matching statements compare to ideal, usually up to shutter size
times subpowers (see `Mates` for this accounting).

* During the shutter: `Core.frame` matches the scaled corrected frame to
  the design frame (hence `Core.relay_twist` for transport);
  `Core.pose_match` for the normalized state displayed in physical
  variables vs. the corresponding point on the design arc.
  `Core.time_pos` etc.: safe conversion back to cylinder time.
* At the left hatch (entrance to shutter): high precision for
  center (`display_origin`).
* Separation via the hull coordinate `U`. Propagate pose/transport match
  outward via host flights (`Outer.shot`). These stay out of
  the region of possible metric change (`Outer.same`), so are
  actual flights too.
* The last section also establishes flight caps for the host; next
  file will deal with variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab

set_option autoImplicit false

local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom

public section
noncomputable section

open scoped Accelerate

open Filter Topology

open Extensions
open scoped Dominance Est EvRW Price
open Gauge Ep Ribbon

/-! ## Basic helpers -/

lemma dom_event {t t' : ℋ ℝ} {z z' : ℋ Pose} {s : ℋ ℝ}
    (a : t-t' ≲ s) (b : z-z' ≲ s) :
    Ray.event t z - Ray.event t' z' ≲ s :=
  (a.cons b.fst).congr (by evt []; funext i; cases i using Fin.cases <;> rfl)

lemma deriv_event {f : ℝ → Pose} {s : ℝ} {v : Pose} (h : HasDerivAt f v s) :
    HasDerivAt (fun t => Ray.event t (f t)) (Ray.event 1 v) s :=
  (hasDerivAt_id' s).xcons h.fst_val

lemma increasing {s t : ℋ ℝ} {f : ℋ (ℝ → ℝ)}
    (h : ∀ u : ℋ ℝ, Ev (u ∈ Set.uIcc s t) → Ev (∃ a, HasDerivAt f a u ∧ 0 < a)) :
    Ev (StrictMonoOn f (Set.uIcc s t)) := by
  have e : Ev (∀ u ∈ Set.uIcc s t, ∃ a, HasDerivAt f a u ∧ 0 < a) :=
    Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr (h u)
  evt [e]
  apply strictMonoOn_of_deriv_pos (convex_uIcc s t)
  · intro u hu
    obtain ⟨a, d, _⟩ := e u hu
    exact d.continuousAt.continuousWithinAt
  · intro u hu
    obtain ⟨a, d, b⟩ := e u (interior_subset hu)
    rwa [d.deriv]

def Arc (θ : ℋ ℝ) : Prop := Ev (θ ∈ Set.Icc 0 1)

lemma arc0 : Arc 0 := Ev.all (by simp)
lemma arc1 : Arc 1 := Ev.all (by simp)

lemma rotation_bd {v : ℋ (X 2)} (hv : ordinary.Dom v 1) :
    ordinary.Dom (Leg.rotation v) 1 := by
  unfold Leg.rotation
  simp only [div_eq_mul_inv]
  est
  dominance

variable {θ : ℋ ℝ}

lemma Arc.bd (h : Arc θ) : ordinary.Dom θ 1 :=
  Dom.of_le (h.mono fun a => by price [a.1, a.2])

/-! ## The ideal sweep and its environment -/

-- Carry the full lab context except when reusing before [Ready].

set_option linter.unusedSectionVars false
variable [Epoch] [Ladder] [Lab] [Ready]

lemma model_clear : ClearAir model := ⟨Ready.model_regular, Ready.model_low⟩
lemma host_clear : ClearAir host := ⟨Ready.host_regular, Ready.host_low⟩

lemma sync : InSync model host (H.val ^ (-0.2:ℝ)) :=
  ⟨model_clear, host_clear, fun x => (Ready.host_vs x).lower (by decide)⟩

variable {q q' : ℋ Query}

/-- Comparing at queries that match to the shutter size. -/
lemma match_shot (h : Short q) (d : q'-q ≲ shutter) :
    K.g.Mates shutter (shoot host q') (shoot model q) :=
  (host_clear.vary h shutter_small d).trans ((sync.compare h).mono (by pay [])).symm

lemma match_shotD (h : Short q) (d : q'-q ≲ shutter) :
    K.g.Mates shutter (fderiv ℝ (shoot host) q') (fderiv ℝ (shoot model) q) :=
  (host_clear.varyD h shutter_small d).trans
    (sync.compareD h shutter_small (by pay []) (by pay [])).symm

lemma leg_ok : Ev (design.Ok model) := Ready.design_ok

lemma pose0_sound : SoundPose design.z := ⟨Ready.pose, Ready.freq⟩

lemma span_in : ordinary.Dom (design.t-design.start) 1 :=
  Ready.span.mono_left (by evt [leg_ok] with l; price [l.lt₁, l.lt₂])

lemma first_short : Short (design.start, design.t, design.z) := ⟨span_in, pose0_sound⟩

lemma before_sound : SoundPose (design.before model) := model_clear.sound first_short

lemma approach_sound : SoundPose approach := host_clear.sound first_short

lemma approach_match : K.g.Mates shutter approach (design.before model) :=
  (sync.compare first_short).symm.fst.mono (by pay [])

lemma bend_approach :
    Ray.event design.t approach - bend ≲ shutter :=
  dom_event (.self_pair _) approach_match.diff

lemma frame_rank (θ : ℋ ℝ) : Ev ((design.frame θ).det ≠ 0) := by
  evt [leg_ok] with l
  simpa [Leg.frame, Mat.det_mm, Leg.rotation_det] using l.det_pos.ne'

namespace Arc
variable (h : Arc θ)
include h

lemma angle : ordinary.Dom (θ • design.turn) 1 := by
  dominance only [h.bd, Ready.turn_speed]

lemma frame : ordinary.Dom (design.frame θ) 1 := by
  unfold Leg.frame
  est [Ready.frame, rotation_bd h.angle]; dominance

lemma inverse : ordinary.Dom (design.frame θ).inv 1 := by
  refine Dom.congr ((rotation_bd h.angle.neg).mm Ready.frame_inv |>.trans (by dominance)) ?_
  evt [leg_ok, frame_rank θ] with l d
  rw [← Mat.mm_one ((Leg.rotation _).mm _), ← Mat.mm_inv d, ← Mat.mm_assoc]
  simp only [Leg.frame, Mat.mm_assoc]
  rw [← Mat.mm_assoc design.F.inv, Mat.inv_mm_self l.det_pos.ne', Mat.one_mm, ← Mat.mm_assoc,
    ← Leg.rotation_add, neg_add_cancel, Leg.rotation_zero, Mat.one_mm]

lemma sweep_bd : ordinary.Dom (design.sweep model θ) 1 := by
  unfold Leg.sweep
  est [before_sound.bd, (model_clear.adm (design.event model)).bd, h.frame]; dominance

lemma sound : SoundPose (design.sweep model θ) := by
  refine ⟨h.sweep_bd, ?_⟩
  have d : ordinary.Dom ((design.frame θ).tp 0) ‖(design.sweep model θ).2‖ :=
    ((model_clear.adm (design.event model)).vel _).congr
      (by evt [leg_ok] with l; exact l.live.sweep_vel _)
  have b := (h.inverse.mv d).coord 0
  refine (b.congr ?_).trans (by dominance)
  evt [frame_rank θ] with d
  exact congrFun (congrFun (Mat.inv_mm_self d) 0) 0

lemma good : Ev (Ray.Good model 0 design.t (design.sweep model θ)) :=
  model_clear.good _ h.sound

lemma pos : Ev (0 < (design.frame θ).tp 0 0) := by
  evt [leg_ok, h.good] with l g
  rw [← l.live.sweep_vel]
  exact g.velocity_pos

lemma speed : ordinary.Dom (1 : ℋ ℝ) ((design.frame θ).tp 0 0) := by
  refine h.sound.lo.trans (((model_clear.adm (design.event model)).lo_vel _).norm.congr_right ?_)
  evt [leg_ok] with l
  rw [l.live.sweep_vel]

/-- Transfer the forward time condition (positivity with size). -/
lemma forward {x : ℋ ℝ} (m : K.g.Mates shutter x ((design.frame θ).tp 0 0)) :
    Ev (0 < x) ∧ K.Mag 0 x :=
  ⟨wins_sign ((design.frame θ).tp 0 0) (by pay [h.pos, h.speed, m.diff]),
    by pay [h.speed, m.diff, m.left]⟩

end Arc

/-! ## Corrected optics compared to the guide frames -/

lemma V_arc (u : ℋ ℝ) : Arc (V u) :=
  Ev.all ⟨Shutter.V_nonneg shutter_pos _, Shutter.V_le_one shutter_pos _⟩

lemma V_in : Ev (V rin = 0) :=
  Ev.all (Shutter.V_eq_zero shutter_pos (by unfold rin; linarith [shutter_pos]))
lemma V_out : Ev (V rout = 1) :=
  Ev.all (Shutter.V_eq_one shutter_pos (by unfold rout; linarith [shutter_pos]))

omit [Ladder] [Ready] in
lemma jac_patch_eq : Ev (jac patch = jac (tube.mapX aim.O)) := by
  evt []
  funext x a i
  unfold patch jac
  rw [fderiv_add_const]

/-- Column factors converting the Fermi coordinate basis to the guide frame. -/
@[expose] def zoom (a : ℝ) : X 4 := ![a, 1, 1, -a⁻¹]
@[expose] def zoomM (a : ℝ) : Mat 4 := fun i j => zoom a i * Mat.one 4 i j
@[expose] def expand [Cur] := zoomM aim.a0

omit [Epoch] [Ladder] [Lab] [Ready] in
lemma mm_zoom (B : Mat 4) (a : ℝ) (i : Fin 4) :
    (B.mm (zoomM a)).tp i = zoom a i • B.tp i := by
  funext j
  simp [Mat.tp, Mat.mm, zoomM, Mat.one, mul_comm]

lemma face_eq (u : ℋ ℝ) :
    Ev (aim.face tube u = (jac patch (ax u)).mm (zoomM (aim.a u))) := by
  evt [jac_patch_eq] with e
  rw [e, Focus.face]
  apply (Function.LeftInverse.injective (g := Mat.tp) (f := Mat.tp) (fun _ => Mat.tp_tp _))
  rw [Mat.tp_tp]
  funext i
  rw [mm_zoom]
  fin_cases i <;> simp [zoom]

lemma OpenU.speed_mates {u : ℋ ℝ} (h : OpenU u) : K.g.Mates shutter aim.a0 (aim.a u) :=
  ⟨by dominance only [Ready.focus.a0], h.focus.speed.val, h.focus.speed_diff.switch⟩

lemma OpenU.zoom {u : ℋ ℝ} (h : OpenU u) :
    K.g.Mates shutter expand (zoomM (aim.a u)) := by
  have z : K.g.Mates shutter (Lab.zoom aim.a0) (Lab.zoom (aim.a u)) := by
    have a := h.speed_mates
    have b := a.inv (by pay [Ready.focus.a0]) (by pay [Ready.focus.a0, a.diff])
    apply Mates.tuple; intro i
    fin_cases i
    · exact a
    · exact .std _
    · exact .std _
    · exact b.neg
  unfold expand zoomM
  est

lemma expand_dom : expand ≲ 1 := in_time.zoom.left

variable {u : ℋ ℝ}

/-- Velocity of the guide position `wall`. -/
@[expose] def walk [Cur] (u : ℝ) := (jac patch (ax u)).tp 0

lemma OpenU.axis_frame (h : OpenU u) :
    K.g.Mates shutter ((jac patch (ax u)).mm (zoomM (aim.a u))) (design.frame (V u)) := by
  evrw [← face_eq u]
  exact .of_right (.of_ordinary (V_arc u).frame) h.focus.face (by pay [])

lemma OpenU.walk_match (h : OpenU u) :
    K.g.Mates shutter (aim.a u • walk u) ((design.frame (V u)).tp 0) := by
  simpa only [mm_zoom] using! h.axis_frame.tp.coord 0

variable {p : ℋ Shot}

namespace Core
variable (h : Core p)
include h

lemma corrected_axis : correct (loc p) - ax p.1 ≲ L :=
  (h.disk.gap.trans (by pay [])).via h.loc_axis

lemma jac_axis : K.g.Mates shutter (jac patch (correct (loc p))) (jac patch (ax p.1)) := by
  have c := h.disk.corrected
  refine ⟨c.gc.jac_patch.val, h.u.axis.gc.jac_patch.val, ?_⟩
  refine (c.step h.u.axis soft ?_).trans (by pay [h.corrected_axis])
  exact fun _ d => ⟨d.gc.jac_patch.uc.diff le_top, fun i =>
    (d.gc.jac_patch.di i).val.trans (by dominance only)⟩

lemma jac_mates : K.g.Mates shutter (optics p) (jac patch (ax p.1)) := by
  have d : K.g.Mates shutter (jac correct (loc p)) (Mat.one 4) :=
    ⟨h.disk.jac_correct.val, .const _, h.disk.jac_gap.trans (by pay [])⟩
  exact (h.jac_axis.mm d).congr
    (h.disk.window_jac_eq.mono fun e => e.eq_of_nhds.symm) (Ev.all (Mat.mm_one _))

lemma frame : K.g.Mates shutter ((optics p).mm expand) (design.frame (V p.1)) :=
  (h.jac_mates.mm h.u.zoom).trans h.u.axis_frame

lemma relay_frame :
    K.g.Mates shutter ((relay p).mm design.F) (design.frame (V p.1)) := by
  have a := h.start.frame.congr (Ev.all rfl) (show Ev (design.frame (V rin) = design.F) by
    evt [V_in] with e; rw [e, Leg.frame_zero])
  have b := (Mates.refl h.relay_sym.val).mm a.symm
  have c : Ev ((relay p).mm ((optics (rin, p.2)).mm expand) =
      ((optics (step p)).mm (link p)).mm expand) := by
    evt [h.start.optics_rank] with d
    unfold relay
    rw [Mat.mm_assoc, ← Mat.mm_assoc (optics _).inv, Mat.inv_mm_self d, Mat.one_mm]
  have l : K.g.Mates shutter (link p) (Mat.one 4) := ⟨h.link_sym.val, .const _, h.link_gap.val⟩
  refine (b.congr (Ev.all rfl) c).trans (Mates.trans ?_ h.stepped.frame)
  simpa only [Mat.mm_one] using ((Mates.refl h.stepped.optics_sym.val).mm l).mm
    (Mates.refl expand_dom)

lemma relay_twist : K.g.Mates shutter (relay p) (design.twist (V p.1)) :=
  (h.relay_frame.mm (.refl (.of_ordinary Ready.frame_inv))).congr
    (by evt [leg_ok] with l; rw [Mat.mm_assoc, Mat.mm_inv l.det_pos.ne', Mat.mm_one])
    (Ev.all rfl)

lemma tangent :
    K.g.Mates shutter ((optics p).mv (vel p)) ((design.frame (V p.1)).tp 0) := by
  refine ((h.jac_mates.mv (h.vel_match.mono (by pay []))).congr (Ev.all rfl)
    ?_).trans h.u.walk_match
  evt []
  funext i
  rw [Mat.mv_smul, Pi.smul_apply, Mat.mv_axis_apply]
  rfl

lemma tangent_pos : Ev (0 < (optics p).mv (vel p) 0) :=
  ((V_arc p.1).forward (h.tangent.coord 0)).1

lemma time_speed : K.Mag 0 ((optics p).mv (dir p) 0) := by
  unfold dir; simp only [Mat.mv_smul, Pi.smul_apply, smul_eq_mul]
  pay! [((V_arc p.1).forward (h.tangent.coord 0)).2, h.vel_size]

lemma time_pos : Ev (0 < (optics p).mv (dir p) 0) := by
  evt [h.vel_pos, h.tangent_pos] with a b
  unfold dir; rw [Mat.mv_smul]
  exact mul_pos (inv_pos.mpr a) b

end Core

/-! ## Cylinder metric and pose match -/

variable {x y : ℋ (X 4)}

lemma near_of (d : x-bend ≲ shutter) : Near x := by
  unfold Near; pay [d]

lemma Near.close (h : Near x) (d : ¬ K.Lo 0 (y-x)) : Near y := by
  unfold Near at *
  have e : Ev (y-bend = (y-x) + (x-bend)) := by evt []; abel
  dominance only [e, d, h]

lemma Near.halo (h : Near x) : Halo x := by
  refine ⟨design.t, 0, ?_, ?_⟩
  · evt [leg_ok] with l; exact l.bend_stage (by simp)
  · evrw [leg_ok.mono fun l => l.live.pose_bend 0]
    exact h

lemma Near.env (h : Near x) : FieldsAt x := Ready.env h.halo

lemma Halo.adm (h : Halo x) : K.g.Adm (realG x) :=
  ⟨(Ready.env h).temporal.mono fun d => d.eventually_temporal.self_of_nhds,
   .of_ordinary (Ready.env h).size⟩

lemma field_match {r : ℋ ℝ} (hr : shutter ≲ r) (d : x-y ≲ r) :
    K.g.Mates r (host x) (model y) :=
  (mates_one d fun z _ => Sym.of_ordinary (Ready.host_low z)).trans
    ((sync.metric y).symm.mono ((show H.val ^ (-0.2:ℝ) ≲ shutter by pay []).trans hr))

lemma Halo.air_match (h : Halo x) (d : x-y ≲ shutter) :
    K.g.Mates shutter (realG x) (model y) := by
  have a : K.g.Mates shutter (realG x) (host x) :=
    ⟨h.adm.bd, (host_clear.admK x).bd, by pay [(Ready.env h).same_small]⟩
  exact a.trans (field_match .refl d)

namespace Core
variable (h : Core p)
include h

lemma bend_gap : here p - bend ≲ shutter :=
  h.disk.wnd_site.via bend_approach

lemma near : Near (here p) := near_of h.bend_gap

lemma physical_match : K.g.Mates shutter (physical (here p)) (model bend) := by
  have a : K.g.Mates shutter (light (loc p)) 1 :=
    ⟨h.disk.light_sym.val, by dominance, h.disk.light_gap⟩
  have b := a.inv (by dominance only [h.disk.light_size]) (by dominance)
  refine (b.smul (h.near.halo.air_match h.bend_gap)).congr ?_ (by evt []; simp)
  evt []
  unfold physical Transmit.physical light here
  rw [← Real.exp_neg, neg_mul_eq_mul_neg, neg_sub]

lemma baton_eq :
    Ev (baton p = (physical (here p)).mv ((optics p).mv (vel p))) := by
  evt [h.optics_rank, h.disk.window_pull, h.disk.still_metric] with d e f
  have a : (physical (here p)).pull (optics p) = still (loc p) := e.eq_of_nhds
  have b : (still (loc p)).mv (vel p) = momentum p := Mat.mv_inv_mv f.det _
  unfold baton
  rw [← b, ← a]
  simp only [Mat.tp_inv, Mat.pull]
  rw [Mat.mm_mv, Mat.mm_mv, Mat.inv_mv_mv (by simpa)]

lemma pose_match : K.g.Mates shutter (display p).2 (design.sweep model (V p.1)) := by
  have a := ((h.physical_match.mv h.tangent).congr (h.baton_eq.mono fun e => e.symm)
    (Ev.all rfl)).tail
  refine Mates.prod ?_ a
  refine .of_right (.of_ordinary before_sound.bd.fst) ?_ (by pay [])
  exact h.bend_gap.tail

lemma display_sound : SoundPose (display p).2 :=
  (V_arc p.1).sound.close (by pay [h.pose_match.diff])

lemma display_good : Ev (Ray.Good realG 0 (display p).1 (display p).2) := by
  evt [h.display_sound.ne, h.near.env.temporal] with n t
  refine Ray.good_null.mpr ⟨?_, n⟩
  rw [Ray.event]
  simpa [display]

end Core

/-! ## Entrance precision

At the shutter entrance, state zero has position exactly the axial point
and section momentum exactly the flat one for reference speed.
This gives a **full** momentum match to accuracy L × shutter by the same
null-root estimate (metric itself flat this precisely).
Then change chart to compare to the incoming host data.
-/

@[expose] def origin [Cur] : Shot := (rin, 0)

lemma at_origin : Core origin := ⟨in_time, Dom.const 0⟩

lemma loc_origin [Cur] : loc origin = ax rin := by
  ext i; cases i using Fin.cases <;> simp [loc0, locN, origin, ax]

lemma here_origin : Ev (here origin = Ray.event design.t approach) := by
  simpa only [here, loc_origin] using! entry_pos

private lemma origin_flat : NearFlat origin (L*shutter) where
  matrix := by
    refine ⟨at_origin.qsym.val, .const _, at_origin.disk.qflat (by pay []) ?_⟩
    simp only [loc0]
    simp only [loc_origin]
    exact .self_pair _
  row := by
    have e : Ev (pencil origin = base origin • flatM 0) := by
      evt [V_in] with e
      funext i
      cases i using Fin.cases <;> simp [pencil, coords, Leg.impulse, origin, e]
    exact (Mates.refl at_origin.pencil_sym.val).congr (Ev.all rfl) e

lemma optics_origin :
    Ev (optics origin = jac (tube.mapX aim.O) (ax rin)) := by
  evt [jac_patch_eq] with e
  rw [optics, loc_origin, ← e]
  exact jac_congr in_window

lemma origin_G : K.g.Mates (L*shutter) (G (ax rin)) flatM := by
  refine .of_right (.const _) ?_ (by pay [])
  have t := tp_tail (u := ax rin 0) (by evt []; price [in_outside, shutter_pos])
  refine ((in_time.good_flat.trans ?_).sub (in_time.axis.gc.p.val.trans ?_)).congr ?_
  · pay []
  · pay! [t]
  · evt []
    change (G (ax rin)+P (ax rin)) - flatM - P (ax rin) = _
    abel

lemma walk_entry :
    Ev (aim.a rin • walk rin = Ray.vel (rawMaster (wall rin - offset)) 0 approach.2) := by
  evt [face_eq rin, Ready.focus.tangent] with e f
  rw [show aim.a rin • walk rin = (aim.face tube rin).tp 0 by rw [e, mm_zoom]; rfl,
    wall, add_sub_cancel_right]
  exact f

private def rawMomentum [Cur] :=
  Ray.cov (rawMaster (wall rin - offset)) 0 approach.2

private lemma rawMomentum_origin :
    Ev ((optics origin).tp.mv rawMomentum =
        base origin • (G (ax rin)).mv (axis (X 4) 0)) := by
  have n : Near (wall rin) := by evrw [entry_wall]; exact near_of bend_approach
  evt [optics_origin, jac_patch_eq, walk_entry, (Ready.patch n).temporal] with d e f g
  rw [rawMomentum, ← Mat.mv_inv_mv g.eventually_temporal.self_of_nhds.lorentz.det
    (Ray.cov _ _ _), ← Ray.vel, ← f]
  have k : walk rin = (jac (tube.mapX aim.O) (ax rin)).mv (axis (X 4) 0) := by
    funext i; rw [Mat.mv_axis_apply, ← e]; rfl
  rw [k, d, Mat.mv_smul, Mat.mv_smul, wall, add_sub_cancel_right]
  unfold G Tube.gX pullMetric Mat.pull
  rw [Mat.mm_mv, Mat.mm_mv]
  rfl

private lemma baton_origin :
    K.g.Mates (L*shutter) (baton origin) rawMomentum := by
  have a := (Mates.refl at_origin.base_sym.val).smul
    (origin_G.mv (.std (axis (X 4) 0)))
  have m := at_origin.momentum_match origin_flat
  rw [flatM_row] at m
  refine ((Mates.refl at_origin.optics_inv.val).tp.mv
    (m.trans a.symm)).congr (Ev.all rfl) ?_
  evt [at_origin.optics_rank, rawMomentum_origin] with b c
  rw [← c, Mat.tp_inv, Mat.inv_mv_mv (by simpa)]

lemma display_origin :
    display origin - (design.t, approach) ≲ L*shutter := by
  have c : X.tail (baton origin) - approach.2 ≲ L*shutter := by
    simpa [rawMomentum, Ray.cov] using! baton_origin.tail.diff
  unfold display
  evrw [here_origin]
  change (design.t - design.t, approach.1 - approach.1,
    X.tail (baton origin) - approach.2) ≲ _
  simp only [sub_self]
  exact Dom.zero.prodMk (Dom.zero.prodMk c)

/-! ## Separating coordinate U -/

lemma Near.master (h : Near x) :
    ¬ K.Lo 0 ((x-offset)-Ray.event 0 approach) := by
  have d : Ev ((x-offset)-Ray.event 0 approach = (x-bend)+(bend-Ray.event design.t approach)) := by
    evt []; rw [sub_add_sub_cancel, sub_sub]
    simp [Ray.event, offset, ← X.cons_add]
  unfold Near at h; pay [h, d, bend_approach.switch]

@[expose] def labels [Cur] (x : X 4) := aim.aim (x-offset)

lemma Near.labels_low (h : Near x) : K.g.Drift 2 labels x (fun _ => 1) 1 :=
  (Ready.focus.aim h.master).1.comp (f := fun y => y-offset)
    (((unit_drift _ _ x).sub (.const _)).fits_one)

lemma Near.U_low (h : Near x) : K.g.Drift 2 U x (fun _ => 1) 1 :=
  h.labels_low.apply 0

lemma Near.dU_low (h : Near x) : K.g.Sym 1 (fderiv ℝ U) x (fun _ => 1) 1 :=
  h.U_low.D_shift (by decide) (fun _ => by dominance)

lemma Near.dU_match {r : ℋ ℝ} (h : Near x) (hr : ¬ K.Lo 0 r) (d : y-x ≲ r) :
    K.g.Mates r (fderiv ℝ U y) (fderiv ℝ U x) :=
  mates_one d fun _ dz => (h.close (by dominance only [hr, dz])).dU_low

lemma Core.wall_gap (h : Core p) : here p - wall p.1 ≲ L := by
  change patch _ - patch _ ≲ L
  refine (h.disk.corrected.step h.u.axis 1 ?_).trans (by pay [h.corrected_axis])
  exact fun _ d => ⟨d.gc.uc_patch.diff le_top, fun i => d.gc.jac_patch.val.tp.coord i⟩

namespace OpenU
variable (h : OpenU u)
include h

lemma wall_gap : wall u - bend ≲ shutter :=
  let h' : Core (u, 0) := ⟨h, .const _⟩
  (h'.wall_gap.switch.trans (by pay! [])).via h'.bend_gap

lemma wall_near : Near (wall u) := near_of h.wall_gap

lemma U_wall : Ev (U (wall u) = u) := by
  have ride := (Ready.focus.sheet h.active).rides 0 (by dominance)
  evt [ride] with d
  rw [U, wall, add_sub_cancel_right, Focus.guide, Tube.mapX, turn_ax]
  have e : ax u = ixt u 0 0 := by
    funext i; fin_cases i <;> rfl
  rw [e]
  exact d.1

lemma walk_bd : walk u ≲ 1 := h.axis.gc.jac_patch.val.tp.coord 0

lemma wall_rate : Ev (HasDerivAt wall (walk u) u) := by
  evt [h.axis.gc.uc_patch.diff le_top] with d
  exact d.along_time

lemma dU_walk : Ev (fderiv ℝ U (wall u) (walk u) = 1) := by
  evt [h.wall_near.U_low.uc.diff (by decide), h.wall_rate,
    h.nhds (p := fun v => U (wall v) = v) (fun _ d => d.U_wall)] with d a e
  exact (d.hasFDerivAt.comp_hasDerivAt _ a).unique ((hasDerivAt_id' u).congr_of_eventuallyEq e)

private lemma walk_forward :
    Ev (0 < aim.a u * walk u 0) ∧ K.Mag 0 (aim.a u * walk u 0) :=
  (V_arc u).forward (h.walk_match.coord 0)

lemma walk_size : K.Mag 0 (walk u 0) := by dominance only [h.walk_forward.2, h.speed]

lemma walk_pos : Ev (0 < walk u 0) := by
  evt [h.walk_forward.1, h.focus.a_pos] with a b
  exact pos_of_mul_pos_right a b.le

end OpenU

lemma Core.U_gap (h : Core p) : U (here p) - p.1 ≲ L := by
  evrw [← h.u.U_wall]
  refine (dom_diff (s := 1) h.wall_gap ?_).trans (by dominance only)
  intro z dz
  have n := h.u.wall_near.close (show ¬ K.Lo 0 (z-_) by pay [dz])
  exact ⟨n.U_low.uc.diff (by decide), n.dU_low.val⟩

variable {t : ℋ ℝ} {z : ℋ Pose}

/-- Rays near an arc pose cross U levels forward. State the velocity comparison
at any accuracy from shutter up to a small power. This flexibility is useful
when starting only with the qualitative power-close condition of `Near`. -/
lemma OpenU.dU_vel {r : ℋ ℝ} (h : OpenU u) (hrs : shutter ≲ r) (hr : ¬ K.Lo 0 r)
    (dt : t-design.t ≲ r) (dz : z-design.sweep model (V u) ≲ r) :
    K.g.Mates r (fderiv ℝ U (Ray.event t z) (Ray.velocity host 0 t z)) (aim.a u) := by
  have s := (V_arc u).sound
  have a := s.close (by dominance only [hr, dz] : ¬ K.Lo 0 (z-_))
  have b := dom_event dt dz
  have v := (field_match hrs b).vel (host_clear.admK _) (model_clear.admK _)
    (Mates.snd (Mates.of_right (.of_ordinary s.bd) dz (by dominance only [hr])))
    (.of_ordinary a.lo) (.of_ordinary s.lo)
  have w : K.g.Mates r (Ray.velocity host 0 t z) (aim.a u • walk u) :=
    (v.congr (Ev.all rfl) (leg_ok.mono fun l => l.live.sweep_vel _)).trans
      (h.walk_match.symm.mono hrs)
  have e := h.wall_near.dU_match hr
    (b.via (h.wall_gap.switch.trans hrs))
  exact (e.apply w).congr (Ev.all rfl) (by
    evt [h.dU_walk] with d
    rw [map_smul, d, smul_eq_mul, mul_one])

lemma OpenU.dU_pos {r : ℋ ℝ} (h : OpenU u) (hrs : shutter ≲ r) (hr : ¬ K.Lo 0 r)
    (dt : t-design.t ≲ r) (dz : z-design.sweep model (V u) ≲ r) :
    Ev (0 < fderiv ℝ U (Ray.event t z) (Ray.event 1 (Ray.rhs host 0 t z))) := by
  have m := h.dU_vel hrs hr dt dz
  have a := wins_sign (aim.a u) (x := fderiv ℝ U (Ray.event t z) (Ray.velocity host 0 t z))
    (by pay [hr, m.diff, h.speed, h.focus.a_pos])
  have s : SoundPose z := (V_arc u).sound.close (by dominance only [hr, dz])
  evt [a, host_clear.good t s] with a g
  rw [g.base, map_smul]; exact mul_pos g.tick_pos a

/-! ## Outer segments

`Outer i v t`: following out from hatch i (left or right),
v the state at left hatch, t any cylinder time from i to the corresponding cut.
-/

@[expose] section

inductive Side
  | left
  | right

def fraction : Side → ℝ
  | .left => 0
  | .right => 1

def sideTime [Cur] : Side → ℝ
  | .left => rin
  | .right => rout

def endTime [Cur] : Side → ℝ
  | .left => design.start
  | .right => design.stop

/-- Clamp time to corresponding ideal side. -/
def stamp [Cur] : Side → ℝ → ℝ
  | .left => fun t => min t design.t
  | .right => fun t => max t design.t

-- Hatch data; and actual and ideal queries, each tracing outward from the joint.

def hatch [Cur] (i : Side) (v : Pose) := emit (sideTime i, v)
def outQ [Cur] (i : Side) (v : Pose) (t : ℝ) : Query := ((hatch i v).1, t, (hatch i v).2)
def refQ [Cur] (i : Side) (t : ℝ) : Query :=
  (design.t, stamp i t, design.sweep model (fraction i))

end

structure Outer (i : Side) (v : ℋ Pose) (t : ℋ ℝ) : Prop where
  bd : v ≲ 1
  out : Ev (t ∈ Set.uIcc (hatch i v).1 (endTime i))

lemma arc_side (i : Side) : Arc (fraction i) := by cases i; exact arc0; exact arc1

lemma side_open (i : Side) : OpenU (sideTime i) := by cases i; exact in_time; exact out_time

lemma side_frac (i : Side) : Ev (V (sideTime i) = fraction i) := by
  cases i; exact V_in; exact V_out

variable {i : Side} {v : ℋ Pose}

lemma side_core (i : Side) (hv : v ≲ 1) : Core (sideTime i, v) :=
  ⟨side_open _, hv⟩

lemma Core.emit_time (h : Core p) : (emit p).1-design.t ≲ shutter :=
  h.stepped.disk.wnd_time

lemma Core.emit_inner (h : Core p) :
    Ev (design.start < (emit p).1 ∧ (emit p).1 < design.stop) := by
  have a : Ev (|(emit p).1-design.t| < |design.t-design.start|) := by
    pay [h.emit_time, Ready.span1]
  have b : Ev (|(emit p).1-design.t| < |design.stop-design.t|) := by
    pay [h.emit_time, Ready.span2]
  evt [a, b, leg_ok] with a b l; price [l.lt₁, l.lt₂]

lemma hatch_match (i : Side) (hv : v ≲ 1) :
    K.g.Mates shutter (hatch i v).2 (design.sweep model (fraction i)) := by
  evrw [← side_frac i]
  exact (side_core i hv).stepped.pose_match

lemma outer_end (i : Side) (hv : v ≲ 1) : Outer i v (endTime i) :=
  ⟨hv, Ev.all Set.right_mem_uIcc⟩

namespace Outer
variable (h : Outer i v t)
include h

lemma core : Core (sideTime i, v) := side_core i h.bd

lemma sub {s : ℋ ℝ} (hs : Ev (s ∈ Set.uIcc (hatch i v).1 t)) : Outer i v s := by
  refine ⟨h.bd, ?_⟩
  evt [hs, h.out] with s t
  exact Set.uIcc_subset_uIcc Set.left_mem_uIcc t s

private lemma timing : Ev (design.Stage (stamp i t) (fraction i) ∧
    |t - stamp i t| ≤ |(hatch i v).1 - design.t| ∧
    match i with
    | .left => t ≤ (hatch i v).1
    | .right => (hatch i v).1 ≤ t) := by
  evt [h.out, h.core.emit_inner, leg_ok] with e p l
  have b := l.lt₁
  have c := l.lt₂
  change design.start < (hatch i v).1 ∧ (hatch i v).1 < design.stop at p
  cases i with
  | left =>
    rw [endTime, Set.uIcc_of_ge p.1.le] at e
    simp only [Leg.Stage, stamp, fraction, Set.mem_Icc]
    exact ⟨⟨by price [e.1], by norm_num, by simp, by simp⟩, by price [e.2], e.2⟩
  | right =>
    rw [endTime, Set.uIcc_of_le p.2.le] at e
    simp only [Leg.Stage, stamp, fraction, Set.mem_Icc]
    exact ⟨⟨by price [e.2], by norm_num, by simp, by simp⟩, by price [e.1], e.1⟩

lemma stage : Ev (design.Stage (stamp i t) (fraction i)) :=
  h.timing.mono fun p => p.1

lemma gap : t-stamp i t ≲ shutter :=
  h.core.emit_time.mono_left (h.timing.mono fun p => p.2.1)

lemma ref_short : Short (refQ i t) :=
  ⟨Ready.span.mono_left (by
    evt [h.stage, leg_ok] with a l
    dsimp [refQ]
    price [l.lt₁, l.lt₂, a.1.1, a.1.2]), (arc_side i).sound⟩

lemma match_query : outQ i v t - refQ i t ≲ shutter :=
  h.core.emit_time.prodMk (h.gap.prodMk (hatch_match i h.bd).diff)

lemma short : Short (outQ i v t) := h.ref_short.close (by pay [h.match_query])

lemma shot : K.g.Mates shutter (shoot host (outQ i v t)) (shoot model (refQ i t)) :=
  match_shot h.ref_short h.match_query

lemma halo : Halo (Ray.event t (shoot host (outQ i v t)).1) := by
  refine ⟨stamp i t, fraction i, h.stage, ?_⟩
  change ¬ K.Lo 0 (_ - Ray.event _ (shoot model (refQ i t)).1)
  pay [dom_event h.gap h.shot.fst.diff]

lemma close_pose {r : ℋ ℝ} (hrs : shutter ≲ r) (hr : ¬ K.Lo 0 r)
    (dt : t-design.t ≲ r) :
    (shoot host (outQ i v t)).1 - design.sweep model (V (sideTime i)) ≲ r := by
  evrw [side_frac i]
  have q : Short ((hatch i v).1, (hatch i v).1, (hatch i v).2) :=
    ⟨.self_pair _, h.short.sound⟩
  have d := dt.via (h.core.emit_time.switch.trans hrs)
  have a :
      outQ i v t - ((hatch i v).1, (hatch i v).1, (hatch i v).2) ≲ r :=
    .prodMk (.self_pair _) (d.prodMk (.self_pair _))
  have b := (host_clear.vary q hr a).fst.diff
  simp only [shoot_self] at b
  exact b.via ((hatch_match i h.bd).diff.trans hrs)

lemma flows : Ev (Ray.Flows host 0 (hatch i v).1 t (hatch i v).2) :=
  host_clear.flows _ _ h.short.sound

lemma grow {r : ℋ ℝ} (hrs : shutter ≲ r) (hr : ¬ K.Lo 0 r)
    (dt : t-design.t ≲ r) :
    Ev (StrictMonoOn (fun s => U (Ray.event s (shoot host (outQ i v s)).1))
      (Set.uIcc (hatch i v).1 t)) := by
  apply increasing; intro s hs
  have d : (hatch i v).1-design.t ≲ r := h.core.emit_time.trans hrs
  have ds := (seg_dom (dt.via d.switch) (by simpa only [segment_eq_uIcc] using hs)).via d
  have a := h.sub hs
  have dz := a.close_pose hrs hr ds
  have e := (side_open i).dU_pos hrs hr ds dz
  have b : Ray.event s (shoot host (outQ i v s)).1 - bend ≲ r :=
    dom_event (z' := design.sweep model (V (sideTime i))) ds dz
  have n : Near (Ray.event s (shoot host (outQ i v s)).1) := by
    unfold Near; dominance only [b, hr]
  evt [e, n.U_low.uc.diff (by decide), a.flows] with e u f
  have g : HasDerivAt (fun y => (shoot host (outQ i v y)).1)
      (Ray.rhs host 0 s (shoot host (outQ i v s)).1) s := f.hasDerivAt
  have c := u.hasFDerivAt.comp_hasDerivAt _ (deriv_event g)
  exact ⟨_, c, e⟩

lemma hatch_U : Ev (|U (Ray.event (hatch i v).1
    (shoot host (outQ i v (hatch i v).1)).1) - sideTime i| ≤ 0.1 * shutter) := by
  simp only [outQ, shoot_self, hatch, emit_event]
  have w : U (showAt (sideTime i, v)) - sideTime i ≲ L :=
    h.core.stepped.U_gap
  have a : Ev (0 < 0.1*shutter) := by evt []; price [shutter_pos]
  pay [w, a]

/-- Separation: if a point is near the bend, we are in the strict U increase
regime from its hatch, so necessarily outside the active zone. -/
lemma same : Ev (realG =ᶠ[𝓝 (Ray.event t (shoot host (outQ i v t)).1)] host) := by
  by_contra d
  obtain ⟨n, a⟩ := (Ready.env h.halo).same d
  let r : ℋ ℝ := |t-design.t| + shutter
  have b : ¬ K.Lo 0 (t-design.t) := by
    have w : t-design.t ≲ ‖Ray.event t (shoot host (outQ i v t)).1 - bend‖ :=
      Dom.self_norm (x := Ray.event t (shoot host (outQ i v t)).1 - bend) |>.coord 0
    unfold Near at n; dominance only [n, w]
  have e := h.grow (r := r) (by unfold r; pay []) (by unfold r; pay [b])
    (by unfold r; pay [])
  apply d
  evt [a, e, h.hatch_U, h.timing] with a e u p
  exfalso
  cases i with
  | left =>
    have m := e.monotoneOn Set.right_mem_uIcc Set.left_mem_uIcc p.2.2
    simp only [sideTime, rin] at u
    price [shutter_pos]
  | right =>
    have m := e.monotoneOn Set.left_mem_uIcc Set.right_mem_uIcc p.2.2
    simp only [sideTime, rout] at u
    price [shutter_pos]

lemma agree : Ev (Ray.Flows realG 0 (hatch i v).1 t (hatch i v).2 ∧
    shoot realG =ᶠ[𝓝 (outQ i v t)] shoot host) := by
  have s : Ev (∀ u ∈ Set.uIcc (hatch i v).1 t,
      realG =ᶠ[𝓝 (Ray.event u (shoot host (outQ i v u)).1)] host) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun e => (h.sub e).same
  evt [s, h.flows] with s f
  have d := f.eventually_congr fun u e => ⟨(s u e).symm, EventuallyEq.rfl⟩
  exact ⟨d.self_of_nhds.1, d.mono fun _ e => Prod.ext e.2.1.symm e.2.2.symm⟩

end Outer

/-! ## Host flight differentiated estimates -/

lemma drift_slow {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {x : ℋ E}
    (lo : K.g.Sym 1 f x (fun _ => 1) 1)
    (hi : K.g.Sym ⊤ f x (fun _ => soft) soft) :
    K.g.Drift ⊤ f x (fun _ => L⁻¹) L⁻¹⁻¹ := by
  apply Drift.of_pd_top hi.uc
  intro i
  have a := hi.di i
  have b := (lo.pd i (l := 0) (by decide)).val
  refine Drift.sym (Drift.of_pd_top a.uc ?_) (by pay! [b])
  exact fun j => ((a.di j).cost (fun _ => by pay [])).mono (by pay [])

lemma Halo.cap (hx : Halo x) : FlightCap K.g ⊤ L⁻¹ host x := by
  have hi := (Ready.env hx).host
  have lo : K.g.Sym 3 host x (fun _ => 1) 1 := .of_ordinary (Ready.host_low x)
  exact ⟨drift_slow (lo.lower (by decide)) (hi.mono (by pay [])),
    drift_slow (lo.D_one 1) (hi.drift.D_shift le_top (fun _ => by pay []))⟩

lemma Outer.flight (h : Outer i v t) :
    Flight K.g ⊤ L⁻¹ host (hatch i v).1 t (hatch i v).2 :=
  (host_clear.safe h.short).flight le_top (by pay []) fun _ e => (h.sub e).halo.cap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab
