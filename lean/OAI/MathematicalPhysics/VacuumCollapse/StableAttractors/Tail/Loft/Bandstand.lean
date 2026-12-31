module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Loft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.SecondTailSafety
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.LoftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Replay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Flux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

-- internal

/-!
# Conductor on the wedge

In a nominal wedge the axis is inside throughout, and the low regularity
and convergence hypotheses suffice to run the axial conductor with unit
amplitude — borrowing safety from the nearby reference station.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology

open Wedge Cyl ER Set Aug Gauge
open Source (Config)

variable {c : Config} {B : Loft c}

/-- The conductor given by the actual metric and slots. -/
def runner (B : Loft c) : ℋ (Source.Conductor c) :=
  ⟨B.p.par.base, B.p.g, B.b, B.p.slots, 1⟩

namespace Good
open scoped Source.Config

variable (h : B.Good)
include h

lemma rates : Ev (B.p.rates = B.b) := h.exact.mono fun g => g.2.2.2.1

lemma axis (t : ℋ ℝ) : Ev (X.cons t focus ∈ B.p.D) := /-impl-/ by
  evt [h.wedge, h.sound] with e hs
  rw [e, ← hs.center]
  exact hs.axis_mem_wedge t

lemma ray (t : ℋ ℝ) : Ev (B.p.ray t ∈ B.p.domain) :=
  (h.axis t).mono fun hy => ⟨_, hy, rfl⟩

lemma set_ray (t : ℋ ℝ) : ordinary.Sym ⊤ B.p.par.base.data (B.p.ray t) 1 1 := /-impl-/
  h.settings (h.tube_mem (h.ray t))

variable [c.Ready]

lemma src : Source.Good c B.b := /-impl-/ h.station.source

lemma usable (t : ℋ ℝ) :
    Ev (Source.Usable (c.arity + 1) B.p.par.base B.p.g B.p.rates t (B.p.slots t)) := /-impl-/ by
  evt [h.rates, (h.safe_slots t).mem, (h.temporal (h.ray t)).mem,
    (h.g_low (h.ray t)).uc c.W le_rfl, (h.set_ray t).uc c.W le_top] with e hs ht g d
  exact ⟨e.symm ▸ h.src, hs, ht, g.lower c.arity_one_W, d.lower c.arity_one_W⟩

lemma runner_plays : Ev (∀ t, B.runner.Plays t) := /-impl-/ by
  apply Ev.forall_iff.mpr
  intro t
  evt [h.usable t, h.rates, h.solves] with g e s
  unfold runner
  rw [← e]
  exact Source.Conductor.plays_unit g (s.1.sol.slots t trivial)
    ((s.1.sol.ok.pose t trivial).scale_cov s.2.1.scale t)

lemma mu : Ev (∀ t, B.runner.mu t = 0) := by
  evt [h.runner_plays] with g
  intro t
  have d : HasDerivAt (fun _ => (1 : ℝ)) (B.runner.mu t * 1) t := (g t).amp
  simpa using d.unique (hasDerivAt_const t (1 : ℝ))

-- begin internal

private lemma near (t : ℋ ℝ) : Source.Conductor.NearStation B.runner B.s t := by
  have ev : Ev (B.runner.event t ∈ B.p.domain) := h.ray t
  have e : Cv (B.runner.frame t - B.s.frame t) 0 :=
    (h.slots t [] (by simp)).post continuousAt_fst
  refine ⟨B.runner.frame t, e, e, ?_, ?_, ?_⟩
  · exact h.g _ ev [] (by simp)
  · exact tendsto_pi_nhds.mpr fun i =>
      h.g _ ev [i] (by simp; budget c [])
  · have e : Ev (B.runner.f = B.s.orbit.par.base) :=
      h.exact.mono fun g => (show B.p.par.base = _ from by rw [g.2.2.2.2])
    apply Cv.congr_ev cv_const
    evt [e]
    rw [e]
    exact (sub_self _).symm

-- end internal

lemma secure {s t : ℋ ℝ} (hst : Ev (s ≤ t)) :
    ∃ n : X 4 → Norms, Source.Conductor.Secure ordinary B.runner n s t := /-impl-/
  Source.Conductor.secure h.station hst
    (h.runner_plays.mono fun g _ _ => Source.Conductor.runs_of_plays (Eventually.of_forall g))
    (fun r _ => h.near r)

end Good

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
