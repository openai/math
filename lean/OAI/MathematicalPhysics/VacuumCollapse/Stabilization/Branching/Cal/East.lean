module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Place
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-! # Expanding metric of a site -/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

abbrev Shell.e (s : Shell) := Cyl.geP s.g

abbrev Site.e (s : Site) := s.shell.e

@[simp] lemma Shell.rep_e (s : Shell) (n : ℕ) : (s.rep n).e = s.e := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
