module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Report
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar

open scoped Names

open_stabilization_methods

/-!
# License for rough trials in the laser solver

To be supplied around the west approximate fields, before even restricting
to zero rack detuning. This lets a solver use wave and renewal bounds after
ensuring the tuning constraint, without negotiating those bounds as a
function of its own tolerance. See Hm.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Branching.Ha SmoothBranching.Ha SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {θ : Turf}

structure Trial (W : Scale) (base : Take θ) (u : Hy (Ground (Ten ℝ))) (s : Hy (Take θ)) :
    Prop where
  fix : Ev (s.P = base.P ∧ s.scene = base.scene ∧ s.damp = base.damp ∧ s.k = 0)
  per : Ev (s.u.Per Set.univ ∧ Function.Periodic s.u base.P)
  tiny : s.u - u ≺₀g[W.poly, Ground.Iso 500001 Set.univ] 1

structure Credit [Cusp.Engine] (W : Scale) (base : Take θ) (u : Hy (Ground (Ten ℝ)))
    (r : Gear.Rack) (p : Hy Props) : Prop where
  slow : Props.Slow W.poly p
  studio {s : Hy (Take θ)} : Trial W base u s →
    Ev (StudioI s.scene s.damp s.k s.u ⊤ s.P)
  values {s : Hy (Take θ)} : Trial W base u s → ∀ (t : Hy ℝ) (x : Hy (V 3)),
    ‖s.u t x‖ ≲ 1 ∧ ‖(clip p.γ).env s.scene s.u t x‖ ≲ 1
  sensor {s : Hy (Take θ)} : Trial W base u s → ∀ z : Hy (V 4),
    Ev (z ∈ base.setup.locus) → ‖s.u.j1.uncurry z‖ ≲ 1
  report {s : Hy (Take θ)} : Trial W base u s →
    Ev (s.Live ⊤ ∧ s.tune r = 0) → Report W.poly p s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar
