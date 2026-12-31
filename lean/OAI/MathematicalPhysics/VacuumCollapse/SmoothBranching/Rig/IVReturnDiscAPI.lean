module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RigNMirror
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Tangent
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

open Stabilization

/-!
# Rank out of the disk

At the entrance into stabilization we use the derivatives of the mounted
readings furnished by the rank disk. Only infinitesimal access is needed
for spinning up the workstation. This step also retains the opposite-side
rate controls; it uses differentiation in the high-regularity cell but not
high derivatives of the disk parametrization.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Rig

open Stabilization.Branching.Cal Cyl Stabilization
open scoped FastInstances

class DiscAPI [SiteCore] : Prop where
  reach {e : Env} {s : Site} {d x a seed}
    (arm : Armed e.farm (cap false) (97 * e.θ.S / 100) (e.job s.P) s d x a seed)
    (head : Header e.farm (cap false) s.shell)
    (depth : e.design.J = e.θ.J)
    (y : Pass.Y (e.job s.P)) (b : Frame.Rates) :
    let j := e.job s.P
    ∃ h dz, Render.CapTangent 2 s.p (97 * e.θ.S / 100) s.g h ∧
      Pass.Allowed j dz ∧ Pass.diff j d.kit s.i (Dials.inputs j x a) (gi h) dz = y ∧
      HasDerivAt (fun t : ℝ => Dials.revRates j seed (s.g + t • h)) b 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
