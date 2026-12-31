module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsChargeSymphony
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIReflection

/-!
# Free solutions in the regular action

For real amplitudes, lifted solutions coincide (up to gauge fixing)
with a plain free solution with the expected Weyl curvature.
For convenience in transferring symplectic products, we give a direct
consequence of gauge equivalence: the difference of these solutions
can be cut off between any two times, by way of solutions in the
enlarged system (`Legato`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Wave.WStable Action Set

variable [Request] [Design] [Scene] [RawKit] [Vac]

class Chorus : Prop where
  play : Ev (∀ x : Tune, Tune.real x → ∃ v u,
    Plain univ v ∧ (∀ p ∈ ESU.half, (v p).F = eyeMix x p) ∧
    Legato univ u ∧
    CRep (projectPhase (freeU (mix x))) (Pack.enc Pack.phase ∘ doublePhase u) ∧
    ∀ t t' : ℝ, t ≠ t' → ∃ w, Legato univ w ∧
      (∀ q, 0 ≤ S3.z q → w (t, q) = u (t, q) - v (t, q)) ∧
      (∀ q, 0 ≤ S3.z q → w (t', q) = 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
