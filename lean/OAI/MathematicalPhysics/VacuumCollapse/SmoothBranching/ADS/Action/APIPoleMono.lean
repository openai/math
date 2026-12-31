module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIPole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolHasMono

/-!
# Orders and principal symbols for raw pole reduction

Only existence of a homogeneous symbol with the estimates is specified
here. Identities for the relevant symbols downstream can then use
uniqueness and symbolic calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Matrix RM Micro
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

class RawPoleMono [RawPole] : Prop where
  z : HasMono (1/2) poleZ
  z_a : HasMono (-1/2) (phaseA ⊚ poleZ)
  test : HasMono (1/2) poleTest
  test_tail : HasMono (-1/2) (phaseTail ⊚ poleTest)
  gauge : HasMono 1 rawGaugeC
  gauge_mul {I : Type} [Fintype I] {X : PerOp I Ix.c}
      (h : HasMono 0 X) (hd : HasMono 0 (highDiffOp ⊚ X)) :
    HasMono 0 (rawGaugeC ⊚ X) ∧
      HasMono 0 (connDiffOp ⊚ (phaseA ⊚ (rawGaugeC ⊚ X)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
