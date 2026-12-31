module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutRates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutTour -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutRefresh -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutFestival

-- internal

/-!
# Uncut retarded response for EAssign

This is a low-order statement for slow forcings, at a general step
envelope. For effective retardation (negligible before a given time) one
can use an envelope rising sharply on a short inverse-subpower timescale.

No linearity in the force asserted.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

section
variable [Epoch]

/-- Rough response to slow forces on the uncut wedge. -/
def UResponds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (P : ℋ ((X 4 → E) → X 4 → E)) : Prop :=
  ∀ f : ℋ (X 4 → E),
    (∀ x : ℋ (X 4), K.g.Sym ⊤ f x (fun _ => RSolver) (w (x 0))) →
    ∃ h : ℋ (X 4 → E), ∀ {x : ℋ (X 4)}, EuInside k x →
      K.g.Sym kHost h x (fun _ => H.val ^ 5) (H.val ^ 20 * w (x 0)) ∧
      ∀ b : ℝ, K.g.Sym ↑(kHost - 100 : ℕ) (P h - f) x 1 (K.val ^ b * w (x 0))

/-- Retarded solve properties for reduced linearization and constraint wave. -/
structure URet (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) : Prop where
  red : UResponds k w ((station.law .inner).linF (gUOn k))
  c : UResponds k w ((station.law .inner).cF (gUOn k))

end

/-- Retarded response at every admissible knob, relative to any step envelope `w`. -/
theorem uretarded : Usually (∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) →
    ∀ w : ℋ (ℝ → ℝ), K.g.StepEnv w → URet k w) := /-impl-/ by
  refine Studio.show_time.mono ?_
  rintro _ ⟨l, c, s⟩ k b w r
  have h := s k b
  exact ⟨fun _ a => h.response_red r a, fun _ a => h.response_c r a⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
