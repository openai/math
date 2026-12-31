module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBraidSpray

/-!
# Calibration inputs

The part of the manifest contract used while calibrating the lasers,
before setting up the full station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest

set_option autoImplicit false

@[expose] public section

open Cyl
open scoped Topology

structure Edges (k : ℕ) (a : Road) (M : Manifest) : Prop where
  δ_pos (n) : 0 < M.δ n
  one_le_toll (n) : 1 ≤ M.toll n
  d_join (n) : M.d n 1 = M.d (n + 1) 0
  d_echo (n t) : Echo (a.pitch n) (M.d n t)
  d_mem (n t) : (cdGauge (k + n)).mem (M.d n t)
  d_cont (n t) : (cdGauge (k + n)).Tendsto (M.d n) (𝓝 t) (M.d n t)
  sprayG : Spray k a.pitch a.raw M.G
  sprayT : Spray k a.pitch M.d M.T

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest
