module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMan

/-!
# Stability of geodesic flow

`Lives.flow_limit_segment` under `[GeoSegmentAPI]`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

class GeoSegmentAPI : Prop where
  /-- Variant of geodesic stability with convergence needed
  only at points along the geodesic segment (or on an arbitrary set `S`
  containing that segment). -/
  flow_limit_segment {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {t : ℝ}
      (ht : g.Lives U p t)
      {S : Set M} (hs : S ⊆ U) (hm : ∀ s ∈ uIcc 0 t, (g.flow U p s).base ∈ S)
      {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞)
      {ι : Type} {l : Filter ι} {G : ι → Lor M} {W : ι → Set M}
      (hG : ∀ᶠ i in l, (G i).Regular 2 (W i))
      (hW : ∀ x ∈ S, ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ W z.1)
      (hT : ∀ x ∈ S, ∀ a, x ∈ (M.chart a).source →
        TendsCAt (k + 1) l (fun i => M.inChart (G i).mat (M.chart a))
          (M.inChart g.mat (M.chart a)) (M.chart a x)) :
      (∀ᶠ z in l ×ˢ 𝓝 (p, t), (G z.1).Lives (W z.1) z.2.1 z.2.2) ∧
        TendsMCAt (M.TM hg.reg₂ ×ᵐ line) (M.TM hg.reg₂) k l
          (fun i => Function.uncurry ((G i).flow (W i))) (Function.uncurry (g.flow U)) (p, t)

namespace Lives
export GeoSegmentAPI (flow_limit_segment)
end Lives

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
