module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeContract

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeOpenSkyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePhotoAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox.ThirdRibbonTubeFace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistTheorems -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox.ThirdRibbonTubeEngine -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubePlanner -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber

-- internal

/-!
# Concluding the planner contract

ELens.1–5.

* The guide frame is close to the desired one.
* Geometry of any step gets us the inputs for the update estimate (`Season.well`).
* At a fixed point we also get `Focused`.
* If the snap is tuned close to nominal, the seed is `Sharp`.
* Close iteration; conclude `plannable`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

noncomputable section

open scoped Accelerate
namespace Saltbox
open scoped Dominance

open Ribbon DraftPlan Deck Set Coord

variable [Epoch] {n : ℕ} {P : Saltbox n} {S : Plot n}

/-! ## Focus -/

section
variable [Cur] {c : Context} {S : Context.State}
  {l : Leg} {inc : Wind}

lemma Stage.display_face {u} (h : Stage c S u 0) :
    display c (c.posn S u) (c.vector S u) = (c.focus S).face (c.tube S) u := by
  rw [Lens.Focus.face, lens_ax]
  apply panel_of h.vector_eq.symm
  · intro i
    fin_cases i <;> exact (h.col_tx _).symm
  · exact congrArg (_ • ·) h.col_last.symm

lemma Stage.door (h : Stage c S entryU 0) :
    (c.focus S).guide (c.tube S) entryU = c.endpoint c.start := by
  rw [guide_chart, h.center, (boards c S).1]

lemma Stage.attack (h : Stage c S entryU 0) :
    ((c.focus S).face (c.tube S) entryU).tp 0 =
      Ray.vel ((c.tube S).base.g ((c.focus S).guide (c.tube S) entryU)) 0 c.inc.2 := by
  rw [h.door, ← h.display_face]
  exact (boards c S).2

lemma goal (hl : c.b.1 = icon l inc) (u j) :
    c.aimHess u j = Lens.goal (c.focus S) l c.h j u := by
  unfold Context.aimHess Context.harmonic Lens.goal Lens.harmonic
  rw [hl]
  split <;> rfl
end

variable [Resources]

/-- The frame from tube Jacobian matches frozen turning frame. -/
lemma Season.cruising_face (h : P.Season S) {u : ℋ ℝ} (hu : P.T.Label u) :
    Twin ((P.focus S P.p).face (P.tube S P.p) u) (shape (P.C P.p) (progress u)) := by
  have hd := h.duo (progress_bd u) (h.motion (h.pool hu).wide)
    (fun q => display (P.C q)) (fun _ g => g.display)
  exact (hd.eq (h.spark.mono fun h => h.shaped _)).left_eq
    ((h.pool hu).now.mono fun h => h.display_face)

lemma Season.well (h : P.Season S) : P.Well S where
  turn_factor := h.turn_factor.cost
  harmonic j := (h.harmonic j).cost
  test := h.test
  geometry := h.geometry
  fermi := h.fermi
  ann := h.ann
  incoming := Test.incomingOK h.test h.geometry h.ann h.req.lift
  poised := h.poise
  start := h.start_null

/-- Calibrated focus when the icon comes from a leg. -/
lemma Season.focused (h : P.Season S) {l : ℋ Leg} {inc : ℋ Wind}
    (hl : Ev ((P.b P.p).1 = icon l inc))
    {Q : ℋ (X n → Fields)}
    (hf : P.Fixed S) (hg : P.T.Graph P.p (P.tube S) (P.incoming S) Q) :
    Lens.Focused (P.focus S P.p) (P.tube S P.p) (Q P.p) l inc P.h :=
  have he : Ev ((P.C P.p).inc = inc) := hl.mono fun h => congrArg Prod.fst h
  have et : Ev ((P.C P.p).roll = l.turn) := hl.mono fun h => congrArg (·.2.2.1) h
  { a0 := by
      change K.Mag 0 (P.C P.p).a0
      dominance only [h.a0.here, h.boost.2]
    entrance := by
      evt [(h.pool entry_label).now, he, h.entrance] with hw he hd
      rw [← he]
      exact hw.door.trans hd
    tangent := by
      evt [(h.pool entry_label).now, he] with hw he
      rw [← he]
      exact hw.attack
    sheet := h.sheet
    aim {x} hx := by
      have hd : Fleck x (Ray.event 0 inc) := Fleck.of_not_lo hx
      apply h.aim
      exact h.scene.move (hd.trans (.of_eq (he.mono fun he => congrArg (Ray.event 0) he.symm)))
    turn := by dominance only [h.roll_unit, et]
    at_shutter {u} hu :=
      have hs : P.Report S Q u := ⟨⟨h.well.air hu, hu, hf⟩, hg⟩
      have hb := h.pool hs.label
      { a_pos := h.freq_positive hb.wide
        speed := hs.speed.onFiber.cost (fun _ => by
          change K.g.Dom P.R _
          dominance only [hs.scales, P.charge])
        speed_deriv := Scale.Bd.zero_iff.mpr hb.freq_deriv.of_ordinary
        speed_diff := hs.poise.speed_diff
        face := ((h.cruising_face hs.label).trans (h.icon_fan hl (progress_bd _))).diff
        null := hs.null
        geod := hs.geod
        calibration j i hj := by
          refine (Scale.Bd.zero_iff.mpr (hs.calibrated ⟨j, hj⟩ i)).congr ?_
          evt [hl] with hl
          rw [goal (c := P.C P.p) (S := S P.p) hl]; rfl
        force := by
          refine hs.host_force.congr ?_
          evt [et, h.boost.1] with et ha
          have hh : (P.C P.p).a0 • (P.C P.p).veer u =
              Shutter.W shutter u • ixt 0 l.turn 0 := by
            rw [Context.veer, flash_eq, et, smul_comm, smul_inv_smul₀ ha.ne']
          rw [← hh]; rfl } }

/-! ## Sharp calibration -/

omit [Resources] in
/-- To match fan, can use any good normalization factor. -/
lemma fan_at {i : ℋ Kit.Lens} {v : ℋ (X 4)} {θ a : ℋ ℝ}
    (ht : Ev (θ ∈ Icc 0 1)) (hp : Ev (0 < a))
    (ha : ordinary.Dom (1 : ℋ ℝ) a)
    (hf : ordinary.Dom (fanVel i θ) 1)
    (hv : Twin v (a • fanVel i θ)) :
    InFan i v := by
  have hd : Twin (v 0) a :=
    (hv.post (fun x => x 0) (by fun_prop)).eq (Ev.all (mul_one _))
  obtain ⟨hp, hb⟩ := hd.fast hp ha
  exact ⟨hp, hb, θ, ht, (hv.trans (hd.symm.smul (.refl hf))).diff⟩

/-- Guide in rebuild in nominal host. -/
def toward (P : Saltbox n) (S : Plot n) : ℋ (ℝ → X 4) :=
  fun u => (P.A.orbit nomLoom (P.seed S P.p) u 0).1

omit [Resources] in
/-- Just the aiming guide pushed to master by nominal chart. -/
lemma toward_eq : Ev (P.toward S = P.nominal (P.y P.p) ∘ P.posn S P.p) := by
  evt []
  funext u
  have he : mark (P.C P.p) (S P.p) u 0 3 = P.posn S P.p u 3 := congrFun mark_zero 3
  change P.A.nominal.E (mark _ _ u 0 3) _ = _
  rw [he]
  rfl

namespace Season
variable (h : P.Season S) (s : Snap P) (hs : Plate.Tuned P.i s.k) {u : ℋ ℝ}
include h

/-- Thus in rebuild too, velocity matches guide tangent. -/
lemma bearing (hu : Wide u) :
    Twin (deriv (P.toward S) u)
      ((P.C P.p).tangent (P.posn S P.p u) (P.vector S P.p u)) := by
  have hx := h.zone hu
  have ha := ((h.jac_twin hx).symm.mv (.refl (h.guided hu).track.here)).eq
    ((h.lit hx).mono fun hl => hl.self_of_nhds.fw _)
  refine ha.left_eq ?_
  evt [toward_eq (P := P) (S := S), h.gliding hu, (h.record_reg hx h.y).diff le_rfl] with he hg hd
  rw [he, jac_mv]
  exact (hd.hasFDerivAt.comp_hasDerivAt u hg.self_of_nhds.pos).deriv.symm

include s hs

/-- If tuned: thus velocity matches nominal turning family, via snap. -/
lemma sweep_fan (hu : Wide u) : InFan P.i (deriv (P.toward S) u) := by
  have ht := progress_in u
  obtain ⟨hp, hm, hf, hd⟩ := s.photo.fan hs _ ht
  have hk := (h.fan_snap s (progress_bd u)).col 0
  apply fan_at (a := (P.C P.p).a0⁻¹ * Plate.front P.i s.k (progress u) 0) ht _ _ hf
  · simp only [← smul_smul]
    have ha := (h.pitch_near hu).inv (h.guided hu).safe
    exact (h.bearing hu).trans (ha.smul ((h.motion hu).snd.trans (hk.trans ⟨hk.right, hd⟩)))
  · evt [hp, h.boost.1] with hp hb; positivity
  · dominance only [hm, h.a0.here, h.boost.2]

/-- Label and velocity both sharp. -/
lemma sharpen : Sharp P.i (P.seed S P.p) where
  key _ hu :=
    let ha := s.link ((h.launching (label_wide (P := P) hu)).trans (h.near_corner s))
    (ha.snd.trans ⟨ha.snd.right, s.photo.sharp hs⟩).diff
  waist _ hu := h.sweep_fan s hs (label_wide (P := P) hu)
end Season

/-! ## Closing -/

lemma rebate : Rebate := fun h _ hu => Air.refit ⟨h.well, hu⟩

lemma Accept.delivery (h : P.Accept) : P.D.Delivery P.i P.b := by
  have he := h.finalSeason rebate
  refine ⟨h.test, he.loaded, he.fermi, he.ann, he.well.incoming, Ev.all rfl, ?_, ?_⟩
  · intro k d hk hb hd hs
    obtain ⟨s, rfl⟩ : ∃ s : Snap P, @s.k = @k := h.make hk hb
    exact he.sharpen s ⟨d, hd, hs⟩
  · intro l inc Q hl hg
    exact he.focused hl (Q := Q) (h.fixed rebate) hg

lemma close : Plannable where
  works {i _ D b} hi hb := Accept.delivery (P := ⟨D, i, b⟩) ⟨hi, hb⟩
  label_dist hi hk := (Photos.stable hi (hk.mono fun h => h.1) (hk.mono fun h => h.2)).2
  icon_size hi hk := by
    obtain ⟨_, _, hc⟩ := Photos.capture hi hk
    exact hc.size
  icon_dist hk hm hi := (Photos.stable hi hk hm).1

end Saltbox
end

-- end internal

public section

/-- Planner solves the design problem on a trial host, with estimates. -/
theorem plannable : Usually Plannable := /-impl-/ by
  have hu : Usually (Photos → WaistRank → Plannable) :=
    Deck.via_salon fun h hp hr => by
      have : Saltbox.Resources :=
        ⟨inferInstance, inferInstance, h, hr, hp⟩
      exact Saltbox.close
  exact (hu.and (photos.and waistRank)).mono fun ⟨f, hp, hr⟩ => f hp hr

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
