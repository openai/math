module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserGlobalKBouquet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Raw exterior data

The exterior cell, and the capture we choose using it. (Only its edge
views are needed by the interior assembly.)
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray

noncomputable section

variable [Base] [Layout] [Plan] [Keys]

namespace Exterior

/-- Exterior cell and its raw data module. -/
class Kit where
  R : Cal.Env → Type
  [add (e : Cal.Env) : AddCommGroup (R e)]
  [mod (e : Cal.Env) : Module ℝ (R e)]
  cell (e : Cal.Env) : ECell (key e) (Cue e) (R e) (Request e)

namespace Kit

attribute [instance_reducible, instance] add mod

class API [Kit] [Requested] [Album.Base] [Tracks] [Bouquet] : Prop where
  builds {e : Cal.Env} (he : Requested.valid e) :
    (cell e).Builds (Bouquet.seed e) Request.nl Request.nlRole
  responds {e : Cal.Env} (he : Requested.valid e)
      {r : Request e} (hr : r.Accepted) (hl : r.kind ≠ .nonlinear) :
    (cell e).Responds (Bouquet.seed e) Request.nl r.point r r.cast (Bouquet.exchange r)

end Kit
end Exterior

open Exterior
namespace GlobalK

variable [Kit]

class RawE where
  path (e : Cal.Env) : Hy (Cue e → Kit.R e)
  response {e : Cal.Env} (r : Request e) : Hy (Bool → Kit.R e)

namespace RawE

variable [RawE]

class API [Requested] [Album.Base] : Prop where
  captured {e : Cal.Env} (he : Requested.valid e) :
    ((Kit.cell e).sheet Request.nl).Captured (key e) (path e)
  rates {e : Cal.Env} (he : Requested.valid e)
      {r : Request e} (hr : r.Accepted) (hl : r.kind ≠ .nonlinear) :
    ((Kit.cell e).thread r).AllRates (path e r.point) (response r)

variable {e : Cal.Env}

def view (p : Hy (Cue e)) (i : Fin (Base.count e)) : Hy View :=
  (Kit.cell e).view i (path e p)

def dview (r : Request e) (i : Fin (Base.count e)) (j : Bool) : Hy View :=
  (Kit.cell e).view i (response r j)

end RawE

end GlobalK

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
