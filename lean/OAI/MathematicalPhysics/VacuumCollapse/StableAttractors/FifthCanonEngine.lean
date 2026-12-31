module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonEngineDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.FabPitch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Fab -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Weather

-- internal

/-!
# Force engine results

`Engine.run` packages the two-branch mixed force calculation in its
differential-algebra setting. Here is the proof map.

* `Faces`: how to take a diagonal (slot-principal) part in a nonlinear
  equation. `Fab.Diagonal`: off-resonant inversions; recursions; rough
  sheet and force cost. These also handle arbitrary singles here; we
  expose this extra generality as results in `Rig.Stage`.
* `Fab.Helm`: single-slot transport, and solving for a gauge. From engine
  inputs, we can reach `Settled`, thus `Ready`.
* `Fab.Cert`: chart + gauge correction, canonical solution `clean`,
  engine `answer`; `Ready.correct` reduces to the sharp case.
* `Fab.Pitch`: at clear input (`Key`), canonical single amplitudes,
  and endpoint intensity components via the helicity readings.
* `Fab.Braid`: the eikonal pair corrections and sharp triple estimate.
  Used here to reach the rephased setting: we have the sharp estimates
  required there, while preserving both intensity and top force.
* `Weather`: mean and dust law in that setting, delivering the desired
  sharp report.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Reckon.DualCache

open ER DualNumber

variable {R : Type} [CommRing R] [Algebra ℚ R] {W : Worth R}

theorem Worth.Separates.dual (h : W.Separates) (a : ℝ) : (W.dual a).Separates := /-impl-/
  Fifth.Canon.Fab.separates_dual h a

theorem Worth.Complete.dual (h : W.Complete) (a : ℝ) : (W.dual a).Complete := /-impl-/
  Fifth.Canon.Fab.complete_dual h a

namespace Fifth.Canon

variable {D : Diff (Fin 4) R} {e d : ℝ}

namespace Rig.Stage

variable {r : Rig D} {b : Sheet R} {x y : Sheet (Band R)}
variable (h : r.Stage W e d b)
include h

/-- Fill all higher slots. -/
theorem extend_wave (c : W.Complete) (all_priced : ∀ x, ∃ a, W.pay a x)
    (single : Slot → Ten R) :
    ∃ x, r.Higher b x ∧ ∀ j, coeffV x.g {j} = single j := /-impl-/
  h.extend_impl c all_priced single

theorem unique_wave (s : W.Separates) (hx : r.Higher b x) (hy : r.Higher b y)
    (bx : Reasonable W x) (by' : Reasonable W y)
    (hxy : ∀ j, coeffV x.g {j} = coeffV y.g {j}) :
    x = y := /-impl-/
  h.unique_impl s hx hy bx by' hxy

/-- Cost of the stripped mixed force. -/
theorem force_cost (hx : r.Higher b x) (bx : Reasonable W x) (p : Slot → ℝ)
    (single : ∀ j, W.vec (p j + (e-1)) (coeffV x.g {j})) :
    W.vec (2*(1-e) + ∑ j, p j) (r.force x) := /-impl-/
  (h.dirty hx bx p single).force

/-- Costs of low modulation frequency and high carrier factor. -/
theorem tones (j : Slot) :
    let k := Ring.inverse r.h * r.imag j
    W.vec 0 (r.low.freq j) ∧ W.pay (1-e) k ∧ IsUnit k ∧ ∀ i, D i k = 0 := /-impl-/
  ⟨h.low j, (h.sharp_stamp j).cost, (h.sharp_stamp j).unit, Fab.sharp_const _ _⟩

end Rig.Stage

namespace Engine
open scoped Reckon

-- begin internal

namespace Key
open scoped Price

open Fab

private theorem cover (i) (a : ℝ) (s : Chord) : a ≤ a + fare (Outlook.fare i) s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by unfold Outlook.fare; split <;> norm_num)

variable [Epoch] [Ladder] {u : Engine D} {U : Four (Band R[ε])}
variable {v : Option Bool → Worth R} {r : ℝ} {q : Reading R}
variable {ζ : Bool → R[ε]}

private theorem storm (h : u.Key U e d v r q) (z : Plumb u.rig ζ (u.clean U)) (i) :
    Storm u.rig ζ (u.clean U) ((v i).dual (lid r)) (Outlook.fare i) e d :=
  ⟨h.canon i le_rfl, h.clean_lineup, h.ok.null, z, h.all i _,
    fun j => amp_to_slot (h.coarse i) (h.amplitude i j),
    fun s hs => (h.tiny_F i hs).mono (cover i _ s)⟩

private theorem sized (h : u.Key U e d v r q) (z : Plumb u.rig ζ (u.clean U)) (i) :
    (weave u.rig ζ (u.clean U) (still u.m) (still u.mInv)).Sized e
      ((u.view v r).coarse i) (Outlook.fare i) :=
  (h.storm z i).woven ⟨h.here.inherit_cost i h.factor, .zero⟩
    ⟨h.here.inherit_cost i h.inv, .zero⟩
    ((h.tiny_lam i).mono (by price)) ((h.tiny_f i).mono (by price))
    (fun s hs => (h.tiny_C i hs).mono (cover i _ s))
    (fun s hs => (h.tiny_ric i hs).mono (cover i _ s))

private theorem sharp (h : u.Key U e d v r q) :
    Weather.Report e (u.view v r) q.leadPair q.shiftPair (u.rig.force (u.clean U)) := by
  have a := globalDesk h.toScene
  obtain ⟨z, hz⟩ := plumb_exists u.rig (a.canon none a.top)
    (a.all none _) (h.complete.dual _) (u.clean U)
  rw [← weave_force (ζ := z) (f := still u.m) (g := still u.mInv) h.clean_lineup]
  have fc := Weather.forecast (d := d) (o := u.view v r) (b := q.leadPair) (s := q.shiftPair)
    (e := e) (w := weave u.rig z (u.clean U) (still u.m) (still u.mInv))
  dsimp only [view] at fc -- reduce rig projection
  refine fc h.speeds h.here.ok (weave_ok h.clean_lineup h.ok.null hz h.scaled) (h.sized hz) ?_
  intro j
  rw [weave_amp, weave_amp]
  exact h.face j

end Key

-- end internal

/-- The response exists, with all prices and covariance guarantees
simultaneous. -/
theorem run [Epoch] [ladder : Ladder] {u : Engine D}
    (scene : u.Scene e d) (input : u.Input) :
    ∃ ρ, u.Correct e d ρ := /-impl-/ by
  obtain ⟨U, hU⟩ := settle scene input
  have h : u.Ready U e d := ⟨scene, input, hU⟩
  exact ⟨_, h.correct (fun loc clear => Key.sharp (U := U) ⟨h.visit loc, clear⟩)⟩

/-! ### Translation helpers

Transfer extracted (untwisted) agreement and covariance errors from
a top-slot encoding. -/

open Finset
variable (D) {b : Sheet R} (g : b.Good)

-- begin internal

open RateLink

private abbrev P := face D (univ : Chord)

include g in
private theorem fields : (P D).Fields (vecMap Nil.C b) b :=
  face_fields D _ (g.map _) (funext fun i => Nil.base_C (ι := Slot) (b i))

private theorem slot {ι : Type} (x : ι → R) : (P D).vec 1 (atTop x) x :=
  face_vec.mpr (fun _ => .single ..)

-- end internal

include g

theorem top_match (t : Targets R) :
    coeffV ((targets t).matchErr D.nil (vecMap Nil.C b)) univ = t.matchErr D b := /-impl-/ by
  apply Nil.FaceV.coeff
  rw [← face_vec (D := D)]
  change (P D).vec 1 _ _
  unfold Targets.matchErr targets; dsimp only
  reckon [fields D g, slot D t.p, slot D t.g, slot D t.f]

theorem top_div (t : Targets R) :
    coeffV ((targets t).divErr D.nil (vecMap Nil.C b)) univ = t.divErr D b := /-impl-/ by
  apply Nil.FaceV.coeff
  rw [← face_vec (D := D)]
  change (P D).vec 1 _ _
  unfold Targets.divErr targets; dsimp only
  reckon [fields D g, slot D t.p]

theorem top_cov (v : Four R) (a c : Targets R) (t : Ten R) :
    coeffV (covErr D.nil (vecMap Nil.C b) (vecMap Nil.C v)
      (targets a) (targets c) (atTop t)) univ = covErr D b v a c t := /-impl-/ by
  have h : (P D).vec 0 (vecMap Nil.C v) v :=
    fun i => face_zero.mpr (Nil.base_C _)
  apply Nil.FaceV.coeff
  rw [← face_vec (D := D)]
  change (P D).vec 1 _ _
  unfold covErr targets; dsimp only
  reckon [fields D g, slot D a.p, slot D c.p, slot D t]

end Engine
end Fifth.Canon

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
