module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SeamDefs

/-!
# Vacuum on a spatial end

Two AP regions overlap with an exact transition (estimates not recorded here).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section

structure Wings where
  raw : Wing → Raw
  seam : Pt → Pt

structure Wings.Ok (A : ℝ) (W : Wings) : Prop where
  works (w : Wing) : Works (w.domain A) (W.raw w)
  equiv (w) : AP.IsEquiv (W.raw w)
  safe (w : Wing) : Safe (w.domain A) (W.raw w)
  seam (p) : Wing.future.band A p → SeamAt (W.raw .past) (W.raw .future) W.seam p

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
