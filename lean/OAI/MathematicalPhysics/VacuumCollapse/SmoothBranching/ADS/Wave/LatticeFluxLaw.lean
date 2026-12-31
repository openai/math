module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncModel

/-!
# Flux law for the truncation

Reflecting proof; see ADS.
Here we separate out its leading, explicit torque contribution:
the axial rotation test of the truncation, including dipoles. Normalize
the sum so the answer is the stress.

We include the inclination gain (squared) in the error bound, and
vanishing at zero inclination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom] [Loft] [Vapor] [Through]

/-- The truncated torque. -/
def Sh.stroke (x : Sh) (i : Site) : K :=
  Trio.pair (x.day.sumField true x.lam i)
    (Trio.rTurn axisZ (budTrio (x.lam i) (x.X i)))

class FluxLaw : Prop where
  across {r x} : Sh.Coast r x → ∀ i, i ≠ 0 →
    PriceTilt (0.01 * Jj) (Loft.tilt i ^ 2)
      (-x.Δ * x.gap i / (2 * x.u i) *
        (∫ᶻ j, (if j ≠ 0 ∧ j ≤ i then x.stroke j else 0) ∂siteZ) -
        Through.stress (x.ρ i) (budImpact (x.lam i) (x.X i)))
  axial {r x} : Sh.Coast r x → ∀ i, i ≠ 0 → Loft.tilt i = 0 →
    (∫ᶻ j, (if j ≠ 0 ∧ j ≤ i then x.stroke j else 0) ∂siteZ) = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
