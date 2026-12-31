module
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion

/-!
# Macro propagation rates

Shared parameters of EHigh's high-frequency local propagation on the three
regions I, X (annulus), X (exterior). All exponents below are relative to K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

variable [Epoch]

/-- Working cutoff exponent (a times σ* in EHigh). We can begin/end high
propagation near this cutoff; some statements use buffers on either side.
Interior uses a cutoff chosen after a; exterior needs σ* chosen before J. -/
@[price_unfold] def base (R : Region) : ℝ :=
  Ep.a * match R with
    | .interior => Epoch.tiny 70000000
    | _ => Epoch.tiny 19100000

/-- Mesh exponent for seam packets, and temporal resolution at seams. -/
@[price_unfold] def mesh (R : Region) : ℝ := R.base / 10000

/-- Soft loss exponent available in local propagation: slow derivative
rates, non-seminorm losses, etc. Installations may support much smaller
losses; take care to preserve any sharper estimates needed by other users. -/
@[price_unfold] def soft (R : Region) : ℝ := R.mesh / 10000

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region
