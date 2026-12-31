module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneActual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePre
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneActual -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial.Fixture -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Gates of the trial host

Before knob selection. Control of gate charts and their stability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

open scoped Dominance

section
variable [Epoch]

/-- Properties of trial gates: regular, close to preliminary gates at a fixed power
precision, stable to arbitrary powers under negligible knob changes, and aimed at
printing ports (for the nice host metric). -/
structure ActualSills (k : ℋ Knob) : Prop where
  /-- Readiness at the gate itself (without periodic translation). -/
  ready_base {p : ℋ Port} :
    Ev (board.HasPort p) →
    Sill.Ready (sillOn k p.gate)
      (ER.tensor (gHostNiceOn k)) (optic.label p) (optic.chirp p)
  time {a : ℋ Addr} :
    Ev (a ∈ board.gates) →
    Ev ((sillOn k a).time = gateTime)
  close {a : ℋ Addr} :
    Ev (a ∈ board.gates) →
    Sill.Close (sillOn k a) (sillPre a) (H.val ^ (-0.47 : ℝ))
  stable {a : ℋ Addr} {l : ℋ Knob} :
    Ev (a ∈ board.gates) → Ev (‖l‖ ≤ 1) → K.Negl (k - l) →
    ∀ b : ℝ, b < 0 → Sill.Close (sillOn k a) (sillOn l a) (K.val ^ b)
  print {p : ℋ Port} {late : ℋ Bool} :
    Ev (board.Prints p late) →
    Ev (Ray.event (printTime late) (Ray.flow (ER.tensor (gHostNiceOn k)) 0
      gateTime (printTime late) ((sillOn k p.gate).center (optic.label p))) =
      chartOn k (X.cons (printTime late) Cyl.focus))

end

open Tune Tune.Serial Tune.Paint -- internal

theorem actualSills : Usually (∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) → ActualSills k) := /-impl-/ by
  apply Usually.mono fixture
  intro ep inst k hk
  have h := trial_lit hk
  constructor
  · exact fun hp => Serial.ready hp (h.data (gate hp)).solid
  · intro a ha
    change Ev ((gateOn (trial k) a).time = gateTime)
    simp only [gateOn, Sill.time, Sill.make_x]
    exact repaint_time ha
  · intro a ha
    have v := h.close ha
    have m : ordinary.Dom error (H.val ^ (-0.47 : ℝ)) := by dominance only
    exact ⟨cv_zero_iff.mpr (by dominance only), v.time, v.dx.trans m,
      fun hz => (v.coords hz).mono m⟩
  · exact fun ha hl hn _ hb => (trial_twin hk hl hn hb).close ha
  · exact fun hp => print_hit hk hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
