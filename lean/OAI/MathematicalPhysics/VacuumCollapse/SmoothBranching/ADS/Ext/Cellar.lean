module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartExtension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIChamber

/-!
# Chamber overlap input

In the exterior construction, the core metric near trapping is sewn to
(a) an upper solution obtained from a global exterior, and
(b) a lower one extending through the horizon. This contract records
the local overlaps and vacuum equation before diagonalisation. In the
attachment with (b), it is important that the input for the compact response
has **exactly** zero divergence forcing and the sources vanish in the lower
collar.

The jet clause is away from the photon *ring*, with no restriction on
time. There are separate contracts for the structure on/near the ring
(e.g. the optical tests in `Reflect.Past.Sky.Whirls`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open Ultra Ax Harbor Ell
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

structure Cellar.OK [Request] [Design] [Moment] [Respond] (g shed : FieldM) : Prop where
  vacuum : ∀ p, srad p ∈ Set.Icc 2.69 3.26 → Seed.Chamber.Vacuum (-3 * m ^ 2) g p
  away : ∀ p, srad p ∈ Set.Icc 2.69 3.26 → (S 210 : ℝ)⁻¹ ≤ Seed.Chamber.gap p →
    jnorm (S 210) (g - Kerr.bl holeSpin) p ≤ h ^ 2 * d ^ (-(S 350 : ℝ))
  lower : ∃ (F : FieldM) (H : FieldV),
    Ell.Chart.Clear h holeSpin (-3 * m ^ 2) F H ∧
    ∀ p, srad p ∈ Set.Icc 2.69 2.78 → g p = cr h holeSpin (-3 * m ^ 2) F H p
  upper : ∀ p, srad p ∈ Set.Icc 3.2 3.26 → g p = shed p

class Cellar [Request] [Design] [Block] [Cask] [Shed] [Respond] : Prop where
  ok : Ev (Cellar.OK Cask.g Shed.g)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
