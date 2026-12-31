module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedNatural

/-!
# Reduction to weighted spaces

This file exposes a package used in solving the stationary inverse problems.
See `ADS.Ext.Ell.ReductionTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Filter Ax Chart Reduced

open Engine Ell.Reg Ultra

/-- Naturality, space preservation, and a way to localize compact bounds
to trimmed subcharts. -/
class ReductionTheory : Prop where
  natural_L (k : Rank) :
    Natural k k false (L k) (L k) (fun s => LForm k s.1 s.2)
  natural_red :
    Natural .m .m true ReducedRic ReducedRic (fun s => redForm s.1 s.2)
  natural_w :
    Natural .m .v true GaugeW GaugeW (fun s => wForm s.1 s.2)
  natural_b :
    Natural .m .v false GaugeB GaugeB (fun s => bForm s.1 s.2)
  natural_sym :
    Natural .v .m false SymD SymD (fun s => symForm s.1 s.2)
  schwarz_regular {k R u} :
    GoodR R → SOK k R u → SOK k R (schwarzOp k u)
  bolt_regular {k R u} :
    GoodR R → BOK k R u → BOK k R (boltOp k u)
  untrim {α : ℝ} {m : ℕ} {k : Rank} {u : Hy (Pair k)} :
    Goodα α → Ev (Linked u) →
    (∀ x : V 4, 2.1 < srad x → srad x < 2.2 → HAt α m x (Prod.fst u)) →
    (∀ x : V 4, rho x < 0.15 → HAt α m x (Prod.snd u)) →
    (∀ x : V 4, x ∈ overlap → HAt α m x (Prod.fst u)) ∧
    (∀ x : V 4, x ∈ wickDom → HAt α m x (Prod.snd u))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
