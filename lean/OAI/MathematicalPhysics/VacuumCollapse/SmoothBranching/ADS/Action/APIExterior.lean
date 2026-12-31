module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGeometry

/-!
# More exterior derivatives

Extend the background operators `connDiff` and `highDiff` to form degrees zero and two,
for the gauges of ADS `xlocal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE
open scoped FastInstances FastInstances.Normed

def connDiff₀ (x : ESU → TAlg) (p : ESU) : Frm TAlg :=
  Ed x p + fun i => (ESU.A₀ i).br (x p)

def connDiff₂ (x : ESU → Two TAlg) (p : ESU) : Tri TAlg :=
  Ed₂ x p + w12 TAlg.br ESU.A₀ (x p)

def highDiff₀ (x : ESU → LorAlg) (p : ESU) : Frm LorAlg :=
  Ed x p + fun i => (ESU.A₀ i).op (x p)

def highDiff₂ (x : ESU → Two LorAlg) (p : ESU) : Tri LorAlg :=
  Ed₂ x p + w12 TAlg.op ESU.A₀ (x p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
