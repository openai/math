module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Base
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

/-!
# Laser ray layout

The choice of actual lanes in our campaign. This layout includes a protected
open set (`ban`) in which beams will be prohibited. The `cost` is a box size:
all our lanes will come from comoving tape addresses fitting in that box.
To post constraints on the wedges we use also a tightness tolerance `ε`.
All these data are chosen before determining wedge levels and caps.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Port.Control

class Layout [Base] where
  port (e : Cal.Env) : Base.Port e → Port.Node
  ban (e : Cal.Env) : Set (V 4)
  L (e : Cal.Env) : ℝ
  width (e : Cal.Env) : ℝ
  cone (e : Cal.Env) : Fin (Base.count e) → Fan
  cost (e : Cal.Env) : ℝ
  ε (e : Cal.Env) : ℝ

namespace Layout

def node [Base] [Layout] (e : Cal.Env) (i : Fin (Base.count e)) :=
  port e (.inl i)

def extra [Base] [Layout] (e : Cal.Env) (i : Pole.Passive e.n) :=
  port e (.inr i)

def fleet [Base] [Layout] (e : Cal.Env) : Fleet (Base.count e) where
  g := (Base.show0 e).site.shell.i
  P := (Base.show0 e).P
  radI := 0.134
  node := node e
  L := L e
  width := width e
  cone := cone e

class Basic [Requested] [Base] [Layout] : Prop where
  nodes {e} (he : Requested.valid e) : port e ∈ Base.pool e
  geometry {e} (he : Requested.valid e) : (fleet e).Geometry
  framed {e} (he : Requested.valid e) : (fleet e).Framed
  cost_pos {e} (he : Requested.valid e) : 0 < cost e
  eps {e} (he : Requested.valid e) : 0 < ε e

end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
