module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.PerturbAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Corner
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.Embark

/-!
# Through-going realization of the old spacetime

Equipped with an extension for the incoming datum and a bona fide
AP solution through the ribbon, we can board the pulse experiment.
This file records geometric success, not the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open AP

variable [ExtractAPI]

/-- The fields on the ribbon are always extracted from the solution
in AP gauge. -/
def Sol.embark (ε : ℝ) (i : Inlet) (s : Sol) : Embark where
  ε := ε
  inlet := i
  edge := s.b.edge
  u := Board.u s.cap
  S := Board.signal s.cap

structure Boarded (k : ℕ) (ε a r : ℝ) (s : Sol) (i : Inlet) : Prop where
  embark : (s.embark ε i).Good k a r
  v : s.b.v = a
  shore : Board.Shore s.cap (Embark.band a r)
  metric {p} : p ∈ (s.embark ε i).ribbon a r →
    s.cap.g (event p) = gmat 1 ((s.embark ε i).u p) p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
