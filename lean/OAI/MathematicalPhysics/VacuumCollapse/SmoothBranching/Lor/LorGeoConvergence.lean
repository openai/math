module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMan

/-!
# Stability of geodesic flow

`Lives.flow_limit` under `[GeoConvergenceAPI]`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

class GeoConvergenceAPI : Prop where
  /-- C^(k+1) convergence of metrics implies C^k convergence of geodesic flows.
  The domains of the varying metrics are allowed to vary too, containing successively
  more of the limiting domain. -/
  flow_limit {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {t : ℝ}
      (ht : g.Lives U p t) {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞)
      {ι : Type} {l : Filter ι} {G : ι → Lor M} {W : ι → Set M}
      (hG : ∀ᶠ i in l, (G i).Regular 2 (W i))
      (hW : ∀ x ∈ U, ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ W z.1)
      (hT : ∀ x ∈ U, ∀ a, x ∈ (M.chart a).source →
        TendsCAt (k + 1) l (fun i => M.inChart (G i).mat (M.chart a))
          (M.inChart g.mat (M.chart a)) (M.chart a x)) :
      (∀ᶠ z in l ×ˢ 𝓝 (p, t), (G z.1).Lives (W z.1) z.2.1 z.2.2) ∧
        TendsMCAt (M.TM hg.reg₂ ×ᵐ line) (M.TM hg.reg₂) k l
          (fun i => Function.uncurry ((G i).flow (W i))) (Function.uncurry (g.flow U)) (p, t)

namespace Lives
export GeoConvergenceAPI (flow_limit)
end Lives

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
