module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint

/-!
# Casimir difference

Contract for the exact differential operator measuring the difference
of the two (positive) Laplacians, on all ambient signed tensor components
(in particular, not restricted to STF).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro
open scoped Matrix

/-- Infinitesimal rotation generator: both tensor slots by `eᵢ × ·`.
No factor two here. -/
def waveCross (i : Fin 3) : Matrix WaveIx WaveIx ℂ :=
  .of fun p q =>
    if p.1 = q.1 then
      (if p.2.2 = q.2.2 then (eps3 i q.2.1 p.2.1 : ℂ) else 0) +
      (if p.2.1 = q.2.1 then (eps3 i q.2.2 p.2.2 : ℂ) else 0)
    else 0

class CasimirAPI : Prop where
  joint_casimir :
    (jointDegree fun _ m k => (((k : ℂ) + 1) ^ 2 - ((m : ℂ) + 1) ^ 2) / 4) =
    ∑ i : Fin 3, (MatOp.mmul (fun _ => waveCross i) ⊚
      (sframeOp i - MatOp.mmul (fun _ => waveCross i)))

  cjoint_casimir [Period] :
    (cjoint fun _ _ m k => (((k : ℂ) + 1) ^ 2 - ((m : ℂ) + 1) ^ 2) / 4) =
    ∑ i : Fin 3, (MatOp.mmul (fun _ => waveCross i) ⊚
      (frameOp i.succ - MatOp.mmul (fun _ => waveCross i)))

export CasimirAPI (joint_casimir cjoint_casimir)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
