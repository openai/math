module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemCellar

/-!
# Stress vector

Reflecting proof, cell mechanics.

Vector version of the stress used in torque estimates, and its
transformation law under rotations. Useful in particular for
comparing the stress across a half-turn.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

def Through.stressVec [Through] [Zoom] (ρ : KS2 → K) (J : KS2 → Fin 3 → K) : Fin 3 → K :=
  fun i => ∫ᶻ x, J x ⬝ᵥ KS2.grad (Through.poisson (kRderiv i ρ)) x ∂kProb2

variable [Request] [Design] [Block] [Loom] [Through]

theorem Bud.stress_eq (x : Bud) : x.stress = Through.stressVec x.ρ x.impact 2 := rfl

class Mem.PressFrame : Prop where
  act {x : Bud} : x.Air → ∀ r α,
    Through.stressVec (x.act r α).ρ (x.act r α).impact =
      KS3.rotate r *ᵥ Through.stressVec x.ρ x.impact
  frame {x : Bud} : x.Air → ∀ r,
    let y := KS2.rotate r
    Through.stressVec x.ρ x.impact =
      KS3.rotate r *ᵥ Through.stressVec (x.ρ ∘ y) (fun n => (KS3.rotate r)ᵀ *ᵥ x.impact (y n))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
