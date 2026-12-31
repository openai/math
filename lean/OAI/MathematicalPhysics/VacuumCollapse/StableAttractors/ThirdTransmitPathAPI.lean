module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitAperture
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweepFrames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change

-- internal

/-!
# Elementary path lemmas

Lemmas on:

* the stages, fan, and rotation at a bend;
* ideal pose/transport/aperture (including the incoming flight);
* cuts, and shifting by a period.

The metric `G` here is in cylinder units, usually the interior station.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Transmit

namespace Leg

variable {l : Leg} {G : X 4 → Mat 4} {θ u : ℝ} {C : ℝ}

theorem Ok.start_stage (h : l.Ok G) : l.Stage l.start 0 :=
  ⟨⟨le_rfl, (h.lt₁.trans h.lt₂).le⟩, ⟨le_rfl, zero_le_one⟩,
   fun _ => rfl, fun e => (h.lt₁.not_gt e).elim⟩

theorem Ok.stop_stage (h : l.Ok G) : l.Stage l.stop 1 :=
  ⟨⟨(h.lt₁.trans h.lt₂).le, le_rfl⟩, ⟨zero_le_one, le_rfl⟩,
   fun e => (h.lt₂.not_gt e).elim, fun _ => rfl⟩

theorem Ok.bend_stage (h : l.Ok G) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    l.Stage l.t θ :=
  ⟨⟨h.lt₁.le, h.lt₂.le⟩, hθ,
   fun e => (lt_irrefl _ e).elim, fun e => (lt_irrefl _ e).elim⟩

theorem rotation_zero : rotation 0 = Mat.one 4 := /-impl-/
  turn_zero

theorem rotation_add (b c : X 2) :
    rotation (b + c) = (rotation b).mm (rotation c) := /-impl-/
  turn_add _ _

theorem rotation_nullFrame (b : X 2) : NullFrame nullMink (rotation b) := /-impl-/
  turn_lor _

theorem rotation_det (b : X 2) : (rotation b).det = 1 := /-impl-/
  turn_det _

theorem frame_zero (l : Leg) : l.frame 0 = l.F := /-impl-/ by
  rw [frame, zero_smul, rotation_zero, Mat.mm_one]

theorem frame_pole (l : Leg) (θ : ℝ) : (l.frame θ).tp 3 = l.pole := /-impl-/
  turn_col _ _

theorem Ok.live (h : l.Ok G) : l.Live G := ⟨h.toFits, h.incoming⟩

namespace Live

theorem z_ne (h : l.Live G) : l.z.2 ≠ 0 := /-impl-/
  h.incoming.start.snd_ne

theorem before_ne (h : l.Live G) : (l.before G).2 ≠ 0 := /-impl-/
  h.pointing.ne

theorem temporal (h : l.Live G) : Temporal (G (l.event G)) := /-impl-/
  h.pointing.temporal

theorem frame (h : l.Live G) (θ : ℝ) : NullFrame (G (l.event G)) (l.frame θ) := /-impl-/
  frame_mm h.nullFrame (rotation_nullFrame _)

theorem ruling_ne (h : l.Live G) : l.ruling G ≠ 0 := /-impl-/
  Fan.pole_ne h.temporal h.equipped

theorem ruling_vel (h : l.Live G) : Ray.vel (G (l.event G)) 0 (l.ruling G) = -l.pole := /-impl-/
  Fan.pole_vel h.temporal h.equipped

theorem twist_zero (h : l.Live G) : l.twist 0 = Mat.one 4 := /-impl-/ by
  rw [twist, frame_zero, Mat.mm_inv h.det_pos.ne']

theorem twist_frame (h : l.Live G) (θ : ℝ) : (l.twist θ).mm l.F = l.frame θ := /-impl-/ by
  rw [twist, Mat.mm_assoc, Mat.inv_mm_self h.det_pos.ne', Mat.mm_one]

theorem sweep_ne (h : l.Live G) (θ : ℝ) : (l.sweep G θ).2 ≠ 0 := /-impl-/
  Fan.aim_ne h.temporal h.equipped _

theorem sweep_vel (h : l.Live G) (θ : ℝ) :
    Ray.vel (G (l.event G)) 0 (l.sweep G θ).2 = (l.frame θ).tp 0 := /-impl-/
  Fan.aim_vel h.temporal h.equipped _

theorem sweep_zero (h : l.Live G) : l.sweep G 0 = l.before G := /-impl-/ by
  refine Prod.ext rfl ?_
  change nose (G (l.event G)) (l.frame 0) = _
  rw [frame_zero]
  exact h.pointing.nose

theorem dir_ne (h : l.Live G) (θ : ℝ) :
    momDir (l.sweep G θ).2 ≠ momDir (l.ruling G) := /-impl-/
  Fan.pole_sep h.temporal h.equipped _

theorem dir_eq (h : l.Live G) (θ : ℝ) :
    momDir (l.sweep G θ).2 =
      swept (G (l.event G)) (momDir (l.before G).2) (momDir (l.sweep G 1).2)
        (momDir (l.ruling G)) θ := /-impl-/ by
  rw [← h.sweep_zero, sight, sight, sight, zero_smul, one_smul]
  exact (Fan.swept_eq h.temporal h.equipped _ _).symm

theorem swept_smooth (h : l.Live G) (θ : ℝ) (k : ℕ∞) :
    ContDiffAt ℝ k
      (fun z : Mat 4 × X 3 × X 3 × X 3 × ℝ =>
        swept z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (G (l.event G), momDir (l.before G).2, momDir (l.sweep G 1).2,
        momDir (l.ruling G), θ) := /-impl-/ by
  rw [← h.sweep_zero, sight, sight, zero_smul, one_smul]
  exact Fan.swept_cat h.temporal h.equipped _ _ _

-- We retain h here (likewise h and hG in shift_before) for API consistency.

set_option linter.unusedVariables false in
theorem pose_bend (h : l.Live G) (θ : ℝ) : l.pose G l.t θ = l.sweep G θ := /-impl-/
  Ray.flow_self

theorem pose_start (h : l.Live G) : l.pose G l.start 0 = l.z := /-impl-/ by
  rw [pose, h.sweep_zero]; exact h.incoming.flow_symm

theorem pose_pre (h : l.Live G) (hG : Ray.Regular G C) (u : ℝ) :
    l.pose G u 0 = Ray.flow G 0 l.start u l.z := /-impl-/ by
  rw [pose, h.sweep_zero]
  exact h.incoming.flow_change ((Flowing.of_regular hG).flows _ _ h.z_ne)

theorem transport_pre (h : l.Live G) (hG : Ray.Regular G C) (u : ℝ) :
    l.transport G u 0 = Ray.transport G 0 l.start u l.z := /-impl-/ by
  rw [transport, h.sweep_zero, h.twist_zero, Mat.one_mm]
  exact h.incoming.transport_change ((Flowing.of_regular hG).flows _ _ h.z_ne)

theorem apBend_pre (h : l.Live G) (J : ℕ) :
    l.apBend G J 0 = id := /-impl-/ by
  funext w
  have e (v) : l.impulse J 0 v = v := by rw [impulse, zero_smul, add_zero]
  simp only [apBend, h.sweep_zero, frame_zero, e]
  exact h.equipped.valid.from_to _ _ _ _

theorem ap_pre (h : l.Live G) (hG : Ray.Regular G C) (J : ℕ) (u : ℝ) :
    l.ap G J u 0 = fderiv ℝ (Ray.flow G 0 l.start u) l.z := /-impl-/ by
  funext w
  rw [ap, h.sweep_zero, h.apBend_pre]
  exact (Flowing.of_regular hG).fly_trans h.z_ne _ _ _ w

end Live

theorem Ok.out_ne (h : l.Ok G) : (l.out G).2 ≠ 0 := /-impl-/
  h.outgoing.good.snd_ne

theorem Ok.dir_injective (h : l.Ok G) :
    Function.Injective (fun θ => momDir (l.sweep G θ).2) := /-impl-/
  Fan.look_injective h.live.temporal h.live.equipped l.turn h.turn_ne

theorem ap_zero (l : Leg) (G : X 4 → Mat 4) (J : ℕ) (u θ : ℝ) :
    l.ap G J u θ 0 = 0 := /-impl-/ by
  rw [← stencil_leg, Stencil.run_zero]

theorem ap_smooth (l : Leg) (G : X 4 → Mat 4) (J : ℕ) (u θ : ℝ) (k : ℕ∞) :
    ContDiff ℝ k (l.ap G J u θ) := /-impl-/ by
  rw [← stencil_leg]
  exact contDiff_iff_contDiffAt.mpr fun _ => stencil_cat contDiffAt_const contDiffAt_id

/-! ## Period shifts

The API assumes regularity of G and Live (the intended case),
even where these hypotheses are unnecessary. -/

theorem shift_zero (l : Leg) : l.shift 0 = l := /-impl-/ by
  simp only [shift, add_zero]

theorem shift_shift (l : Leg) (d e : ℝ) : (l.shift d).shift e = l.shift (d + e) := /-impl-/ by
  simp only [shift, add_assoc]

theorem shift_stage (d : ℝ) :
    (l.shift d).Stage (u + d) θ ↔ l.Stage u θ := /-impl-/ by
  simp only [Stage, Set.mem_Icc, shift, add_le_add_iff_right, add_lt_add_iff_right]

variable {d : ℝ} (hG : Ray.Regular G C) (hp : Function.Periodic G (X.cons d 0))
include hG hp

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Live.shift_before (h : l.Live G) : (l.shift d).before G = l.before G := /-impl-/ by
  simp only [before, Leg.shift, Ray.flow_periodic hp]

theorem Live.shift_event (h : l.Live G) :
    (l.shift d).event G = l.event G + X.cons d 0 := /-impl-/ by
  rw [event, event, h.shift_before hG hp]
  exact event_add ..

theorem Live.shift_sweep (h : l.Live G) : (l.shift d).sweep G = l.sweep G := /-impl-/ by
  funext θ
  rw [sweep, sweep, h.shift_before hG hp, h.shift_event hG hp, hp _]
  rfl

theorem Live.shift_ruling (h : l.Live G) : (l.shift d).ruling G = l.ruling G := /-impl-/ by
  rw [ruling, ruling, h.shift_event hG hp, hp _]; rfl

theorem Live.shift_pose (h : l.Live G) (u : ℝ) :
    (l.shift d).pose G (u + d) = l.pose G u := /-impl-/ by
  funext θ
  rw [pose, pose, h.shift_sweep hG hp]
  simp only [Leg.shift, Ray.flow_periodic hp]

theorem Live.shift_out (h : l.Live G) : (l.shift d).out G = l.out G := /-impl-/
  congrFun (h.shift_pose hG hp _) _

theorem Live.shift_transport (h : l.Live G) (u : ℝ) :
    (l.shift d).transport G (u + d) = l.transport G u := /-impl-/ by
  funext θ
  rw [transport, transport, h.shift_sweep hG hp]
  simp only [Leg.shift, Ray.transport_periodic hp]; rfl

theorem Live.shift_ap (h : l.Live G) (J : ℕ) (u : ℝ) :
    (l.shift d).ap G J (u + d) = l.ap G J u := /-impl-/ by
  funext θ w
  simp only [ap, apBend, h.shift_before hG hp, h.shift_sweep hG hp]
  simp only [Leg.shift, Ray.flow_periodic hp, Ray.jcoord, Ray.unjcoord, gamma_phys_add hp]
  rfl

theorem Live.shift_apOut (h : l.Live G) :
    (l.shift d).apOut G = l.apOut G := /-impl-/
  funext fun J => congrFun (h.shift_ap hG hp J _) _

theorem Live.shift (h : l.Live G) : (l.shift d).Live G := /-impl-/ by
  refine ⟨⟨?_, ?_, h.det_pos⟩, (Ray.flows_periodic hp).mpr h.incoming⟩
  · rw [h.shift_event hG hp, hp _]; exact h.nullFrame
  · rw [h.shift_event hG hp, hp _, h.shift_before hG hp]; exact h.velocity

theorem Ok.shift (h : l.Ok G) : (l.shift d).Ok G := /-impl-/ by
  have p := h.live.shift hG hp
  refine ⟨p.toFits, add_lt_add_left h.lt₁ d, add_lt_add_left h.lt₂ d,
    h.turn_ne, p.incoming, ?_⟩
  rw [h.live.shift_sweep hG hp]
  exact (Ray.flows_periodic hp).mpr h.outgoing

theorem Short.shift {D : District} {span : ℝ} (h : l.Short G D span)
    (pd : D.Periodic d) : (l.shift d).Short G D span := /-impl-/ by
  have p := h.toOk.live
  refine ⟨h.toOk.shift hG hp, ?_, ?_, ?_, ?_⟩
  · simpa [Leg.shift] using h.length_lt
  · intro u θ hs
    obtain ⟨u, rfl⟩ := (Equiv.addRight d).surjective u
    change (l.shift d).Stage (u + d) θ at hs
    change Ray.event (u + d) ((l.shift d).pose G (u + d) θ) ∈ _
    rw [p.shift_pose hG hp, event_add]
    exact (pd.region _).mpr (h.region ((Leg.shift_stage d).mp hs))
  · intro u θ hs
    obtain ⟨u, rfl⟩ := (Equiv.addRight d).surjective u
    change (l.shift d).Stage (u + d) θ at hs
    simp only [Equiv.coe_addRight, p.shift_pose hG hp, event_add, pd.corridor _]
    exact h.corridor ((Leg.shift_stage d).mp hs)
  · rw [p.shift_ruling hG hp, p.shift_event hG hp, pd.rulings _]
    exact h.ruling

end Leg

/-! ## Wire lemmas -/

namespace Wire

variable {w : Wire} {G : X 4 → Mat 4} {i j : ℕ}

theorem cut_n (w : Wire) : w.cut w.n = w.last.stop :=
  ite_eq_right (lt_irrefl _)

theorem start (hi : i < w.n) : (w.leg i).start = w.cut i :=
  (ite_eq_left hi).symm

theorem Ok.cut_zero (h : w.Ok G) : w.cut 0 = w.first.start :=
  (start h.pos).symm

theorem Ok.cut_lt (h : w.Ok G) (hij : i < j) (hj : j ≤ w.n) :
    w.cut i < w.cut j := by
  have step k (hk : k < w.n) : w.cut k < w.cut (k + 1) := by
    rw [← start hk, ← h.stop k hk]
    exact (h.ok _ hk).lt₁.trans (h.ok _ hk).lt₂
  induction j, hij using Nat.le_induction with
  | base => exact step i hj
  | succ k _ ih => exact (ih (by omega)).trans (step k hj)

theorem Ok.cut_le (h : w.Ok G) (hij : i ≤ j) (hj : j ≤ w.n) :
    w.cut i ≤ w.cut j := by
  rcases hij.eq_or_lt with rfl | e
  · exact le_rfl
  · exact (h.cut_lt e hj).le

theorem Ok.covers (h : w.Ok G) {t : ℝ} (ht : t ∈ Set.Icc (w.cut 0) (w.cut w.n)) :
    ∃ k < w.n, t ∈ Set.Icc (w.leg k).start (w.leg k).stop := by
  by_contra! hh
  have step (k) (hk : k < w.n) (e : w.cut k ≤ t) : w.cut (k + 1) < t := by
    by_contra! he
    exact hh k hk ⟨(start hk).trans_le e, (h.stop k hk).symm ▸ he⟩
  have strict (i : ℕ) (hp : 1 ≤ i) (hi : i ≤ w.n) : w.cut i < t := by
    induction i, hp using Nat.le_induction with
    | base => exact step 0 h.pos ht.1
    | succ k _ ih => exact step k hi (ih (by omega)).le
  exact ht.2.not_gt (strict w.n h.pos le_rfl)

theorem shift_zero (w : Wire) : w.shift 0 = w := by
  simp only [shift, Leg.shift_zero]

theorem shift_shift (w : Wire) (d e : ℝ) : (w.shift d).shift e = w.shift (d + e) := by
  simp only [shift, Leg.shift_shift]

theorem shift_cut (w : Wire) (d : ℝ) (i : ℕ) :
    (w.shift d).cut i = w.cut i + d := by
  unfold cut shift
  split <;> rfl

variable {d C : ℝ} (hG : Ray.Regular G C) (hp : Function.Periodic G (X.cons d 0))
include hG hp

theorem Ok.shift (h : w.Ok G) : (w.shift d).Ok G := by
  refine ⟨h.pos, fun i hi => (h.ok i hi).shift hG hp, fun i hi => ?_⟩
  rw [shift_cut, ← h.stop i hi]
  rfl

theorem Joined.shift (hj : w.Joined G) (h : w.Ok G) : (w.shift d).Joined G := by
  intro i hi
  have hn : i + 1 < w.n := hi
  exact ((h.ok i (by omega)).live.shift_out hG hp).trans (hj i hn)

end Wire

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
