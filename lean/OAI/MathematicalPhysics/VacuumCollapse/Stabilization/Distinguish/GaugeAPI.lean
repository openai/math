module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.EastDevice
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Gauge erasure for the center matrix
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching
open Stabilization.Branching
open Stabilization.Branching.Cal

class GaugeAPI [SiteCore] : Prop where
  gauge {d k} {cfg : East.Config d} {φ : Farm} {s : Shell}
      (h : Heart φ 0.196 s)
      (cd : Cyl.IsCd (96 * φ.θ.S / 100 : ℕ) s.g)
      (holds : cfg.Holds φ.θ k s) :
    (cfg.device φ.θ s.P).Gauge (75 * φ.θ.S / 100) s.P s.e 0

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish
