module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreWindow

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalExtensions
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EarlyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Proper

/-!
# Nonuniqueness (interface)

The only smallness inputs here are those already built into `Ready` and
successful restoration and properness of the restored copy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
open Set

public class ContinuationAPI : Prop where
  distinct {j : ℕ} {a beacon b} {s : Setup a beacon b} {f m}
    {p : Place s.scene.N} {σ} :
    200 ≤ j → a.c.lam = 0 → CoreOut.Windowable a.c j →
    s.Ready f m → s.scene.Restored p f → p.g.MG univ σ → (s.deck m).Proper p →
    DistinctExtensions p.g univ (range σ) j

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
