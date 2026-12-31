module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.BridgeCore
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field

/-!
# Secant smoothness of ray labels
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge

set_option autoImplicit false

open SmoothBranching
open scoped Extensions.Matrix

open Set Filter Kerr SmoothBranching.Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-- A ray we observe in source and sky charts; it need not be winning. -/
structure Sight (c : Cyl) (f : V 3 → ℝ) (s t : Bool) (x : V 2) : Prop where
  lt : f (sph.param s x) < 2
  hit : c.Hit (launch f (sph.param s x))
  denom : sph.denom t (c.hit (launch f (sph.param s x))) ≠ 0

/-- The source-to-sky Jacobian and its spatial derivative inherit secant smoothness
from the edge and the projected metric jets. -/
class QuadAPI : Prop where
  see {c : Cyl} {M f s t x} :
    c.HasLens f M → (c.lens f).Winner s t x → Sight c f s t x

  observe {θ : Quad} {c : Cyl} {M} {ci : Hy (Four → Cyl)}
      {f : V 3 → ℝ} {fi : Hy (Four → V 3 → ℝ)} {s t} {x : Hy (Four → V 2)} :
    c.Outflow →
    (∀ a, Cyl.Tends 6 M uf (fun j ↦ @ci j a) c) →
    (∀ z, Scri.OK M z → Scri.projects M z ∈ c.dom →
      θ.SmoothAt 5 (fun a ↦ Scri.gw (ci a).g ∘ Scri.projects M)
        (Scri.gw c.g ∘ Scri.projects M) z) →
    (∀ n, rad n = 1 → θ.SmoothAt 5 fi f n) →
    θ.Smooth x →
    Sight c f s t (Quad.limit x) →
    (∀ a, Ev (Sight (ci a) (fi a) s t (x a))) ∧
    θ.Smooth (fun a ↦ ((ci a).lens (fi a)).J s t (x a))

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge
