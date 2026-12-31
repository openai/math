module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensLabDay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wire
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowExact

/-!
# Using the tested optics on the tuned layout

Across a wire's legs the final low-passed metric agrees with the
nice uncut one on a neighborhood of interest. Access the optical
estimates from the lab tests. Entry to capture is `Slot.armed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate

open scoped Dominance Epoch EvRW
open Ep Filter Topology Gauge

epoch_bundle Viewing where
  day := labDay
  low := lowBook
  w := wedges
  fill := Fill.nominal

attribute [scoped instance] Viewing.day

variable [Epoch]

@[expose] section

/-- A leg index on the tuned layout. -/
def Slot (p : ℋ Port) (i : ℋ ℕ) : Prop := Test tuned p i

abbrev gFinal : ℋ Field := ER.tensor g0
@[instance_reducible] def atlas (p : ℋ Port) (i : ℋ ℕ) :=
  desk tuned p i gFinal

end

variable [Viewing]

lemma final_in_play : InPlay tuned gFinal := by
  intro x h
  have away : ¬ Cv (dist x (station.orbit.ray (x 0))) 0 := by
    rw [cv_zero_iff]; dominance! only [h.away]
  have hw : Ev (x ∈ work 58) := h.work_in.mono fun w => mono_work (by norm_num) w
  exact (low_exact Viewing.low Viewing.w Viewing.fill hw away).2.mono fun a =>
    a.mono fun _ e => congrArg ER.unpack e

namespace Slot
variable {p : ℋ Port} {i : ℋ ℕ}

omit [Viewing] in
lemma mk (w : Ev (board.IsWire p)) (d : Ev (i < (txWire tuned.1 p).n)) :
    Slot p i := ⟨.all tuned_norm, w, d⟩

variable (s : Slot p i)
include s

lemma can : CanTest tuned p i gFinal := LabDay.test s final_in_play

lemma ready : letI := atlas p i; Lab.Ready := s.can.ready
lemma armed : letI := atlas p i; Lab.Armed := s.can.armed

lemma mimic : Leg.Mimic ((txWire tuned.1 p).leg i) gFinal stationI
    (aperture (lensPrice p)) :=
  Test.mimic s final_in_play

lemma transfer : Leg.Indistinguishable ((txWire tuned.1 p).leg i) ((txWire tuned.1 p).leg i)
    gFinal (specimen tuned) (aperture (lensPrice p)) := by
  have a := Test.stability s (.all tuned_norm)
    (by simp only [sub_self]; dominance) final_in_play
  exact ⟨by simpa only [neg_sub] using! a.out.neg,
    by simpa only [neg_sub] using! a.par.neg,
    fun w d => by simpa only [neg_sub] using! (a.ap w d).neg⟩

private lemma cut_trace {v : ℋ Pose} (h : K.Bd 0 v) :
    Traces gFinal ((txWire tuned.1 p).cut i) ((txWire tuned.1 p).cut i)
      (((txWire tuned.1 p).leg i).z + aperture (lensPrice p) • v) := by
  evrw [aperture_eq p,
    ← (Test.valid s).mono fun d => Wire.start d]
  let := atlas p i
  have : Lab.Ready := s.ready
  exact ((Lab.starts_launch (Scale.Bd.zero_iff.mp h)).spot
    (Lab.leg_ok.mono fun d => d.start_stage.1)).traces

end Slot

/-- Apply relay to a wire with a matched plan. -/
lemma chain {p : ℋ Port} {P : ℋ Wire.Plan} (w : Ev (board.IsWire p))
    (h : Wire.Matched (txWire tuned.1 p) gFinal stationI P) :
    Wire.Chain (txWire tuned.1 p) gFinal P (aperture (lensPrice p)) := by
  have : Ladder := inferInstance
  have t := (TxTrials.trial (Test.norm (.all tuned_norm)) w).stride
  refine h.chain t.ok t.count ?_ ?_ ?_ ?_
    (fun i d => (Slot.mk w d).mimic) (fun i d _ => (Slot.mk w d).cut_trace)
  · dominance
  all_goals
    evrw [aperture_eq p]
    dominance only [(gaugeH_mem p).1, (gaugeH_mem p).2, Lab.epsilon.1, Lab.epsilon.2]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
