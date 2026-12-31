module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.HistoryStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreasePaint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReady

/-!
# Interface: further geometry on the creased workspace

Once basic properties including sky completion, paint, and the parametrization
of the horizon are in place, derive the asserted properties of the creases,
cut and (absence of visible) trapping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History

set_option autoImplicit false

public section

open Filter Set Topology
open World
open scoped ContDiff

class API [Run] [Chambers] [Worlds] [Skies] : Prop where
  trap : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let F := Skies.sky n
    w.Ready ∞ (Run.d n) (Chambers.gi n) F →
    BoxMatch w.g w.ec w.ann (Chambers.ge n) →
    Geometry w → Hot w → Param w.g w.P w.HC →
    F.Paint w.g w.h (w.preC ∩ w.P) w.preC w.P w.D →
    F.End w.g w.h (w.preC ∩ w.P) w.preC w.P w.D →
      ∀ K, w.g.OuterTrapSet w.P K → ∀ x ∈ K, ∀ y ∈ w.D \ w.P, ¬ w.h.Causal w.D x y
  final : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let F := Skies.sky n
    w.Ready ∞ (Run.d n) (Chambers.gi n) F →
    BoxMatch w.g w.ec w.ann (Chambers.ge n) →
    Geometry w → Hot w → Param w.g w.P w.HC →
    F.Paint w.g w.h (w.preC ∩ w.P) w.preC w.P w.D →
    F.End w.g w.h (w.preC ∩ w.P) w.preC w.P w.D →
      Historical w.g (w.preC ∩ w.P) w.P w.HC w.h w.preC w.D F

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History
