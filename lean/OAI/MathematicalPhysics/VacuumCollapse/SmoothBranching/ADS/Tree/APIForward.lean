module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDistBasic

/-!
# Forward kernel reduction

Knowing an identity of pair operators away from forward support
and the calibration behavior of its terms, conclude the exact
identity (up to a multiple of the symmetric chiral projection).

This is formulated abstractly, with no dependence on bulk kernel
formulas. The proof uses a finite filtration of forward-supported
operator germs and reads its symbols via phase-projected packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

public class ForwardAPI : Prop where
  conclude {K M L : PairOp} {q : ℝ} {a b : ℂ}
    (hK : IsPairOp K) (hM : IsPairOp M) (hL : IsPairOp L)
    (hcK : IsCalibrated (quartic K) q)
    (hcM : IsCalibratedAll (quartic M) 1)
    (hcL : HasLogGrowth (quartic L))
    (hs : SameOn forwardᶜ (kernel (K - a • M - b • L)) 0) :
    a = q ∧ b = 0 ∧ ∃ d : ℂ, ∀ ⦃f⦄, Rapid f → K f = (q : ℂ) • M f + d • project f

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
