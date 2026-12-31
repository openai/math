module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.East
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish

open Stabilization

/-!
# Absence of Killing fields, from host prerequisites
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching
open Set Filter Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Regauge
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

class HeaderAPI [Cal.SiteCore] : Prop where
  noKilling {φ r} {t : Cal.Shell} {u : Ground (Ten ℝ)}
      (h : Cal.Header φ r t)
      (e : ∀ z, sp z ∈ ke 0.196 → t.e z = Ha.met u z) :
    Coord.NoKilling (physical u) {z | 0.130 < radF (sp z)}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish
