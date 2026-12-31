module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Exposure
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReferenceCore.ReferenceCoreTrack
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Annals
public import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.Flow.RoomAPI
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Incident.IncidentProfiles
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Core reference-point estimate

Paper II A19 variant, along a core particle.

Check stability one leg at a time; in particular, compare the disturbance
to the **local** winding-leg cost before paying for multiple windings.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer.ReferenceCore

open Set Analysis.AsymptoticField JoinedLayer BufferedCylinder Day Material

@[expose] public noncomputable section

variable [Scale] [p : Params] [Page]

abbrev tolerance := Real.exp (-p.B 300.5)

/-- Evolutions over a reference particle. To use the stability estimate
with a given matrix, check two conditions:

* Through the long part (winding to acceleration): a tolerance on
  its distance from the linearized incident used through the layer.
* Throughout, including during the remaining very short interval:
  an upper bound. -/
structure Probe (I : Set 𝓡) (y : 𝓡 → AsymptoticVector3)
    (B : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  day : I ⊆ Slot.collar
  traj : CTraj (Page.layer.current Page.v) y I
  ni : NearlyInternalOn (Function.uncurry B) (I ×ˢ univ)
  linear : ∀ u ∈ I, ∃ L : AsymptoticVector3 →L[𝓡] AsymptoticVector3, B u = ⇑L
  est : ∀ u ∈ I, Page.layer.Seed u (y u) ∧ ‖y u‖ ≤ 1 ∧
    (u ≤ ChamberSolution.seam → ∀ v, ‖B u v - clin Page.v y u v‖ ≤ tolerance * ‖v‖) ∧
    ∀ v, ‖B u v‖ ≤ Program.cost * ‖v‖

variable [Day]

/-- From any gate, such evolutions are stable both ways, at
coarse charges as for the motion itself. -/
class Safe : Prop where
  robust {i} : i ≤ passes → ∀ {s t}, uIcc s t ⊆ Ici (gate i) →
    ∀ {y B}, Probe (uIcc s t) y B → LinStable B s t (roadCost i)

end

/-! ## The robust reference estimate -/

open scoped FastCol

noncomputable section
variable [Scale] [p : Params] [Page]
  {I : Set 𝓡} {y : 𝓡 → AsymptoticVector3}
    {B : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (P : Probe I y B) {a b : 𝓡}
include P

theorem pay {M ε : ℝ} {A : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (s : uIcc a b ⊆ I)
    (h : LinStable A a b M) (e : 0 ≤ ε) (tiny : ‖b - a‖ * M * ε < 1)
    (close : ∀ t ∈ uIcc a b, ∀ v, ‖B t v - A t v‖ ≤ ε * ‖v‖) :
    LinStable B a b M :=
  h.perturb e tiny (P.ni.mono (prod_mono s Subset.rfl))
    (fun t ht => P.linear t (s ht)) close

variable [FarApart]

theorem late (s : uIcc a b ⊆ I) (ge : uIcc a b ⊆ Ici ChamberSolution.seam) :
    LinStable B a b 1 := by
  refine pay P s linStable_zero (show 0 ≤ Program.cost from Real.exp_nonneg _) ?_
    (fun _ ht _ => by rw [sub_zero]; exact (P.est _ (s ht)).2.2.2 _)
  have small {t} (ht : t ∈ uIcc a b) : ‖t - 1‖ ≤ ‖Slot.t0‖ := by
    apply Slot.collar_norm (P.day (s ht)) (ge ht) _ _ Slot.collarWidth_le
    · simp [ChamberSolution.seam]
    · rw [Slot.norm_last_sub_one]; tfast
  rw [← sub_sub_sub_cancel_right b a 1]
  trop [small left_mem_uIcc, small right_mem_uIcc]

variable (time : I ⊆ Ici 0)
include time

theorem early {M} (s : uIcc a b ⊆ I) (le : uIcc a b ⊆ Iic ChamberSolution.seam)
    (h : LinStable (clin Page.v y) a b M) (hm : M ≤ Real.exp (p.B 300)) :
    LinStable B a b M := by
  refine pay P s h (show 0 ≤ tolerance from Real.exp_nonneg _) ?_
    (fun _ ht => (P.est _ (s ht)).2.2.1 (le ht))
  have small {t} (ht : t ∈ uIcc a b) := Slot.norm_le_one (P.day (s ht)) (time (s ht))
  have length : ‖b - a‖ ≤ 1 := by trop [small left_mem_uIcc, small right_mem_uIcc]
  trop [length, hm, h.nonneg]

theorem early_room {M W L} {J : Set 𝓡}
    (r : Room (Page.layer.current Page.v) Page.v J W L M)
    (s : uIcc a b ⊆ I) (le : uIcc a b ⊆ Iic ChamberSolution.seam) (j : uIcc a b ⊆ J)
    (w : 1 ≤ W) (m : M ≤ Real.exp (p.B 300)) :
    LinStable B a b M :=
  early P time s le
    (r.program j (P.traj.mono s) ((P.est _ (s left_mem_uIcc)).2.1.trans w)) m

/-! ## Bill the A3 acceleration piece -/

open ChamberSolution MovingLoop

private abbrev fee := Real.exp (p.B 5)

variable [VJet.ColPotential]
wvariable PromptSet FromArchive ChamberSolution.ParcelLaw Prepared Playback TrackMatches

theorem accel (s : uIcc a b ⊆ I) (times : uIcc a b ⊆ Icc ChargingGeometry.entry seam)
    (side : uIcc a b ⊆ Iic ChargingGeometry.join ∨ uIcc a b ⊆ Ici ChargingGeometry.join) :
    LinStable B a b fee := by
  refine early P time s (times.trans Icc_subset_Iic_self) ?_ (by tfast)
  have f : uIcc a b ⊆ first :=
    times.trans (ord_first.out entry_first seam_first)
  have e : uIcc a b ⊆ hours := f.trans first_hours
  have smooth := Prepared.steady side (P.traj.ni.mono s) (fun t ht =>
    (ParcelLaw.parcel PromptSet.ok).seed_small (f ht)
      (FromArchive.shows.seed (e ht) (P.est t (s ht)).1))
  apply smooth.congr
  intro t ht
  unfold clin
  rw [FromArchive.shows.ambient (e ht), ChamberSolution.input,
    Incident.earlyVel PromptSet.ok.trial (mem_Iio.mp (f ht).2).le, add_zero,
    ← eval_tone]

theorem archived (s : uIcc a b ⊆ I) (after : uIcc a b ⊆ Ici ChargingGeometry.entry) :
    LinStable B a b (fee * fee) := by
  rw [← mul_one (fee * fee)]
  refine LinStable.split seam (by tfast) le_rfl ?_
    (fun ss => late P (ss.trans s))
  intro u v ss before
  have timing : uIcc u v ⊆ Icc ChargingGeometry.entry seam := fun _ ht => ⟨after (ss ht), before ht⟩
  have budget : 1 ≤ fee := by tfast
  exact LinStable.split ChargingGeometry.join budget budget
    (fun sub side => accel P time (sub.trans (ss.trans s)) (sub.trans timing) (.inl side))
    (fun sub side => accel P time (sub.trans (ss.trans s)) (sub.trans timing) (.inr side))

wvariable Guard.PackRoom

theorem parked (s : uIcc a b ⊆ I) (ge : uIcc a b ⊆ Ici park) :
    LinStable B a b fieldCost := by
  refine (LinStable.split ChargingGeometry.entry (M := Real.exp (p.B 270)) (by tfast)
    (N := fee * fee) (by tfast) ?_ (fun ss => archived P time (ss.trans s))).weaken (by tfast)
  intro u v ss le
  exact early_room P time Guard.PackRoom.room (ss.trans s)
    (le.trans (Iic_subset_Iic.mpr entry_seam.le))
    (fun _ ht => ⟨ge (ss ht), le ht⟩) (by tfast) (by tfast)

/-! ## Winding back to any gate -/

wvariable Dates DayOK Tick AppointmentOK SeasonSet FromRT BufferedCylinder.Pieces

theorem rewind {i} (hi : i ≤ passes) (s : uIcc a b ⊆ I) (ge : uIcc a b ⊆ Ici (gate i)) :
    LinStable B a b (roadCost i) := by
  induction hi using Nat.decreasingInduction generalizing a b with
  | self =>
    rw [roadCost, rest_passes, one_pow, mul_one]
    exact parked P time s ge
  | of_succ i hi ih =>
    have old : 1 ≤ roadCost (i + 1) := by trop [one_le_rest (i + 1)]
    have mesh := one_lt_turns
    refine (LinStable.split (gate (i + 1)) (M := (loom.turns ^ 3) ^ 2) (by trop [mesh])
      old ?_ (fun sub => ih (sub.trans s))).weaken ?_
    · intro u v sub le
      have lo := sub.trans ge
      have next := ((Pieces.whole SeasonSet.valid).next hi).inner
      have leg := next.mono (J := uIcc u v)
        (fun _ ht => HyperfiniteJoining.Icc_subset_stage ⟨lo ht, le ht⟩)
      have start : Signal.launch ≤ gate i := AppointmentOK.launch ▸ (Dates.launch_lt hi.le).le
      have stop := (Dates.gate_le hi).trans Dates.park_lt.le
      have rt : uIcc u v ⊆ rtStage := fun _ ht =>
        HyperfiniteJoining.Icc_subset_stage ⟨start.trans (lo ht), le_trans (le ht) stop⟩
      have room := leg.congr (FromRT.shows.flow.mono rt) (FromRT.shows.ambient.mono rt)
      have early : gate (i + 1) ≤ seam :=
        stop.trans ((Tick.tip.trans Tick.fold).le.trans entry_seam.le)
      exact early_room P time room (sub.trans s) (le.trans (Iic_subset_Iic.mpr early))
        Subset.rfl le_rfl (by trop [mesh, DayOK.mesh])
    · have e : rest i = rest (i + 1) * loom.turns := by
        rw [rest, show passes - i = passes - (i + 1) + 1 by omega, pow_succ]
      rw [roadCost, roadCost, e]
      trop [mesh, one_le_rest (i + 1)]

end

public theorem safe [HarmColAlgebra] :
    WStep (FarApart Dates DayOK Tick AppointmentOK SeasonSet FromRT BufferedCylinder.Pieces
      Tock Guard.PackRoom PromptSet FromArchive ChamberSolution.ParcelLaw
      Prepared MovingLoop.Playback MovingLoop.TrackMatches)
      (: Safe) := by
  filter_upwards
  intros
  constructor
  intro i hi _ _ ge _ _ P
  have start : 0 ≤ Day.launch := by
    rw [← AppointmentOK.launch, ← Tock.launch]
    exact (Tick.turn.trans Tock.past).le
  exact rewind P (ge.trans (Ici_subset_Ici.mpr (start.trans (Dates.launch_lt hi).le)))
    hi Subset.rfl ge

end HarmonicTransfer.ReferenceCore

end OAI.MathematicalPhysics.NavierStokes
