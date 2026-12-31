module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Uniform.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Rig

/-!
# Patch optics from near-flatness on the zoom tile

* The zoom model is a valid model to use with `Way.Uniform`.
* Exact geometry of lanes and flux agrees with the `Inlet` geometry
  on the diamond.
* The uniform estimates required for a `Harbor` hold; the regularized
  density has bounded derivatives, including across the caustic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Stab.Port Stab.Laser Stab.Laser.Ray Ultra Stab.Laser.Polar.Reef EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Scaled tile geometry tends to flat. `X` is standard; no approach estimates
asked near the edge. -/
def Chalk (W : Hy Way) (i : Hy UnitID) (m : ℕ) : Prop :=
  W.w i ≺ 1 ∧ ∀ X : V 4, ‖X‖ < 1 →
    Uniform.Approach m (fun y => (W.w i)⁻¹ • (W.zoomG i y - eta 4)) 0 X

structure Charges (W : Hy Way) (i : Hy UnitID) : Prop where
  harbor (a : Scale) {p : Hy (V 4 → Reduced.Param)} : Ev (W.Wet i p) →
    (∀ X : Hy (V 4), Ev (‖X‖ < 1) → Polar.TameAt .base p X) →
    1 ≲[a.slim] W.w i → (Harbor.mk (W.inlet i p) L a).Core
  density (p : Hy (V 4 → Reduced.Param)) {q : Hy Pnt} {l : Hy Label} :
    Ev (q ∈ circle) → Ev (l ∈ (W.inlet i p).labels) →
    Ev ((W.inlet i p).c.cone.launch q = l.pnt q.r) →
    Polar.TameAt .base (W.inlet i p).density (l, q.r)

class API : Prop where
  flat {W : Hy Way} {i : Hy UnitID} {m : ℕ} :
    Ev W.Foot → Ev (W.has i) → Chalk W i m →
    Uniform.Flat (W.zoomModel i) (W.w i) m
  patches {W : Hy Way} :
    Ev W.Optics → (∀ i : Hy UnitID, Ev (W.has i) → Chalk W i 100) →
    Ev W.Patches
  charges {W : Hy Way} {i : Hy UnitID} :
    Ev W.Optics → Ev (W.has i) → (∀ m : ℕ, Chalk W i m) →
    Charges W i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom
