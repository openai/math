module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode

/-!
# Controller: selected base station and designs

At a requested environment, `show0` is the station before laser deformation,
ready for stabilization. It comes with a nonempty open pool of possible
physical node configurations. Thus we can adjust for further clearance
conditions. The bare gains are shared, nonpositive.

For the pinned spectral test one can use a circle of **any** radius
at least `radius`, which gives room to choose it later.

This file has only the data; separate contracts provide the properties
when the campaign is requested.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false

@[expose] public section

class Base where
  show0 (e : Cal.Env) : Show e.θ
  count (e : Cal.Env) : ℕ
  gain (e : Cal.Env) : Fin (count e) → ℝ
  pool (e : Cal.Env) : Set (Fin (count e) → Node)
  radius (e : Cal.Env) : ℝ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
