module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Access
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalBaseE
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI

/-!
# Extended station along the access path

The expanding sheet and its dynamics work equally well when
we replace the metric by the canonical global extension.
We also tighten the radius bounds using radial shells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section

open Set World Geometry Cyl
open scoped Matrix.Norms.Elementwise

structure OnOverlay (h : Sheet) (e : Bichar.Met) (P : ℝ) : Prop where
  edge : h.Edge (extendE e) 0.114 stop
  bounds : ∀ s x, h.r s x ∈ Ioo 0.136 0.183
  periodic : h.Periodic (extendE e) P
  mult : h.m (extendE e) = h.m e
  strict {J σ} : h.Strict e σ J → h.Strict (extendE e) σ J
  north {J src sink} : h.North e J src sink → h.North (extendE e) J src sink

structure Overlay (e : Bichar.Met) (P : ℝ) (G M : ℕ) : Prop where
  setup : EdgeSetup e P rim stop G
  cd : ContDiff ℝ M (extendE e)
  sliced : ∀ p, Sliced (extendE e p)
  onEdge {h : Sheet} : h.Edge e rim stop → OnOverlay h e P

class OverlayAPI : Prop where
  overlay {z : Zone} {p : ℕ} {g} : Floor z p g → z.Proper →
    Overlay (ge g) (shift p) z.θ.G z.θ.M

namespace Floor
export OverlayAPI (overlay)
end Floor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
