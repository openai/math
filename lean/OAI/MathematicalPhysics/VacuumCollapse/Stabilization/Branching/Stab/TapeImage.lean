module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Chamber metrics
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open SmoothBranching

variable {θ : Turf}

def Take.I (s : Take θ) : Bichar.Met := Ha.met s.u

def Run.E (s : Run θ) : Bichar.Met := Ha.met s.v

def Take.dI (s : Take θ) : Ground (EAlg.Ten ℝ) →ₗ[ℝ] Bichar.Met := Ha.dmet s.u

def Run.dE (s : Run θ) : Ground (EAlg.Ten ℝ) →ₗ[ℝ] Bichar.Met := Ha.dmet s.v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
