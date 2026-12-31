module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EarlyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.PhysicalComes

/-!
# The asymptotically flat slice (§19 strength of incoming pulse)

Auxiliary spatial tails reaching the actual spacetime and sitting on smooth
Cauchy surfaces. Proof: `Slice.Proof`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Slice

set_option autoImplicit false
noncomputable section

open Set

class API : Prop where
  /-- The Ferry's ADM reading passes to the actual solution. -/
  read {a beacon b} {u : Setup a beacon b} {f m} {p : Place u.scene.N} {P zeroTT} :
    u.Ready f m → u.scene.Restored p f → b.Comes P zeroTT →
    HasADM p.g univ P zeroTT

export API (read)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Slice
