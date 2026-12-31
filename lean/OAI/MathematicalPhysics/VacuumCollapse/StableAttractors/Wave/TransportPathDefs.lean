module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Ray segment hypotheses

Hypotheses under which we analyze one ray or all the rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ray Set Torus

variable {ι : Type}

/-- Regular principal ray segment. Use `traj` on this set.
The interval has no preferred direction. -/
structure RayPath (q : X 4 → WP) (e : Bool) (s t : ℝ) (z : Phase 3) : Prop where
  flows : Ode.Flows (fun r => Ray.hamil (ham q e r)) s t z
  ne (r : ℝ) (hr : r ∈ uIcc s t) : (traj q e s r z).2 ≠ 0
  good (r : ℝ) (hr : r ∈ uIcc s t) : (q (event r (traj q e s r z))).Good
  c2 (r : ℝ) (hr : r ∈ uIcc s t) : CAt 2 q (event r (traj q e s r z))

/-- Hypothesis for transport along a segment. -/
structure Track [Fintype ι] (L : LinearEq ι) (e : Bool) (s t : ℝ) (z : Phase 3) : Prop
    extends RayPath L.prin e s t z where
  reg (r : ℝ) (hr : r ∈ uIcc s t) : CAt 1 L (event r (traj L.prin e s r z))

/-- Hypothesis for global transport on a spatially periodic slab.
Used on open intervals in high-frequency propagation. -/
structure LinearEq.Backdrop [Fintype ι] (L : LinearEq ι) (k : ℕ∞) (I : Set ℝ) : Prop where
  reg : COn k L {x | x 0 ∈ I}
  per (t : ℝ) (ht : t ∈ I) : Per (slice L t)
  good (x : X 4) (hx : x 0 ∈ I) : (L.prin x).Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
