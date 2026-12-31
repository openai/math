module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Assets
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.East
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-!
# Policy for the reverse pass

The post-stabilization site should still be usable as a **pre**-stabilization
site with the chambers interchanged. Thus the policy remembers the forward
environment and preserves its posture (laser flag false) and site marks in
that orientation. Its available east devices are kit devices mounted at the
site with adjustable knobs; the meter includes the red rates, improving
the rank conclusion for the physical vacuum tangent spaces.

For the laser, request a special such device. Build with aperture footprint
keeping the relevant sockets and settings strictly inside the horizon.
Only the red ray itself runs on the horizon; for it we take its initial
data exactly as seed. Thus under motion at small speed the fixed kit will
work within an arbitrarily slightly enlarged collar of the closed inside.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open Stabilization.Branching.Cal Stabilization.Branching.Stab

/-- Strict footprint for all but the red ray. -/
def vault (s : Shell) : Set (V 4) :=
  {x ∈ enclosure | s.sheet.gap x < 0}

def aperture (s : Shell) : Aperture :=
  { Aperture.simple enclosure with keep := fun _ => vault s, guard := fun _ => vault s }

variable [SiteCore] [SiteData]

def policy (f : Env) : Policy where
  Supports s := Posture f false s.rev.shell ∧ SiteMarks f s.rev
  Mount s d u := ∃ c : Card,
    c.kit.Works (f.job s.P) f.θ.S ∧
    d = c.device (f.job s.P) ∧ c.Installed (f.job s.P) s.rev.i u s.record
  Special s d u := ∃ c : Card,
    d = c.device (f.job s.P) ∧ c.Installed (f.job s.P) s.rev.i u s.record ∧
    c.kit.Built (f.job s.P) f.θ.S (aperture s.rev.shell)
      s.rev.i (c.knob (f.job s.P) u) s.record

/-- Hypotheses to use the policy. `f` is the forward environment, `e` is
the one which will be used with the policy in reverse stabilization. -/
structure Partner (f e : Env) : Prop where
  farm : f.farm = e.farm
  optical : f.design.J = f.θ.J
  depth : e.design.J = e.θ.J
  noWrite : f.circuit.writes = ∅
  partner : e.policy = policy f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
