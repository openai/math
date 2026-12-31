module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Chamber metrics
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

variable {θ : Turf}

def Take.I (s : Take θ) : Bichar.Met := Ha.met s.u

def Run.E (s : Run θ) : Bichar.Met := Ha.met s.v

def Take.dI (s : Take θ) : Ground (EAlg.Ten ℝ) →ₗ[ℝ] Bichar.Met := Ha.dmet s.u

def Run.dE (s : Run θ) : Ground (EAlg.Ten ℝ) →ₗ[ℝ] Bichar.Met := Ha.dmet s.v

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
