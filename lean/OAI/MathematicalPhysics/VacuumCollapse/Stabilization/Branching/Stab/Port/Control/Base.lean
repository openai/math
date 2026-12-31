module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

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

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

class Base where
  show0 (e : Cal.Env) : Show e.θ
  count (e : Cal.Env) : ℕ
  gain (e : Cal.Env) : Fin (count e) → ℝ
  /-- Signed per-node polynomial knob before the controller's power law. -/
  level (e : Cal.Env) : Fin (count e) → Pole.Pot e.n →L[ℝ] ℝ
  /-- Passive nodes are used for tests of the bordered solve, never
  as active controllers. Normalizations are chosen with the design. -/
  pool (e : Cal.Env) : Set (Fin (count e) ⊕ Pole.Passive e.n → Node)
  readScale (e : Cal.Env) : Pole.Passive e.n → ℝ
  sendScale (e : Cal.Env) : Pole.Passive e.n → ℝ
  radius (e : Cal.Env) : ℝ

set_option linter.dupNamespace false in
protected abbrev Base.Port [Base] (e : Cal.Env) := Fin (Base.count e) ⊕ Pole.Passive e.n

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
