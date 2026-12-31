module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Barrel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TFillTable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.MoonAPI

/-!
# Compact-region certificate, after both runs

On the compact band we only use finitely many jets at any point.
This lets us cash in the estimates as soon as we have a comparison
with the stationary venue, or one of the private active venues
(in screw coordinates). In particular we don't need to inspect
any series in the junction iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Sky.Photon
open scoped ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design]

/-- Enough for both the ring and angular-capture tests. -/
structure Wax [Moment] (g : Field4) : Prop where
  loaded : Barrel.Loaded g
  envelope :
    let F := d ^ (-(S 300 : ℝ))
    ∃ c : Fin 4 → ℝ, (∀ i, |c i - 0.005| ≤ F ^ (-0.95 : ℝ)) ∧
      ∀ x ∈ Band, RSky.Bounds photonWidth F c g x
  close (x) : x ∈ Band → ‖g x - Kerr.bl 0 x‖ ≤ d ^ (S 190 : ℝ)
  bounded : ∃ B : ℝ, ∀ x ∈ Band, jnorm 1 g x ≤ B
  far (x) : x ∈ Band → 0.089 ≤ R photonWidth x → R photonWidth x ≤ 2.01 →
    jnorm 2 (g - Kerr.bl 0) x ≤ d ^ (S 190 : ℝ)
  away (x) : 2.74 ≤ Ax.srad x → Ax.srad x ≤ 3.26 →
    1 / (S 210 : ℝ) ≤ |Ax.srad x - 3| + |x 3| →
    jnorm (S 215) (g - Kerr.bl holeSpin) x ≤ h ^ 2 * d ^ (-(S 340 : ℝ))

open Fill Silo Stage
class Cipher [Forecast] [Block] [Aperture] [Vista] [Play] [MainEnv] [DiskEnv] [Table] :
    Prop where
  stamp : Ev (∀ g, ours.Evaluates g → Wax g)
  lower : Ev (∀ x, 2.677 ≤ Ax.srad x → Ax.srad x ≤ 2.75 →
    jnorm (S 215) (ours.venue .main - Kerr.bl holeSpin) x ≤ h ^ 2 * d ^ (-(S 340 : ℝ)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
