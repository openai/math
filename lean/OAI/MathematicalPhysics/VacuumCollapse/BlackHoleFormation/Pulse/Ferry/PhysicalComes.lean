module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.ScaleMeter.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeNook

/-!
# Spatial tail information carried by the Ferry

Given these properties from the pulse construction, we will show that
the ADM readings occur on a Cauchy slice in the final spacetime.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
noncomputable section
open SmoothBranching

open Kerr ADM Physical.ScaleMeter Filter
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff

/-- Records the value of four-momentum and extra decay switch,
as well as room ensuring that we really reach spatial infinity in P. -/
def Comes (b : Ferry) (p : V 4) (zeroTT : Prop) : Prop :=
  b.Room ∧
  (∀ᶠ z in comap x (𝓝[>] 0) ⊓ comap (fun z : V 4 => z 0 * x z) (𝓝 1),
    ContDiffAt ℝ ∞ b.hP.mat z) ∧
  ∃ E V, ∃ c : Charge, Compatible E V ∧ c.Smooth ∧ (∀ k, E.Fits k c b.hP.mat) ∧
    p = b.R • V.read c ∧ (zeroTT → ∃ m, c.Sch m)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
