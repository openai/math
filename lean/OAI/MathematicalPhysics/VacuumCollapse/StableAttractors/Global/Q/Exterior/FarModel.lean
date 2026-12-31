module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarExterior
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Match
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ShellRadial

/-!
# Lifted frame interface for far evolution

`Model` retains the DN system solution for the reference exterior,
as a stable comparison solution.
Bounds uniform over zoom factors D on fixed annuli (not requiring
D literally dyadic), including points at Scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open DN

/-- Double-null model of the exterior with uniform dyadic control. -/
structure Model (e : Exterior) (v : DN.Field) : Prop extends Benchmark e where
  sol : Sol 4000 v e.shape
  match_metric : Matches v e.h e.shape
  rad : Radial v
  normalized : ∀ x ∈ tube e.shape, x.1.2 = 0 → b (v x) = 0 ∧ horiz (v x) = Mat.one 2
  bounds {D : ℋ ℝ} {x : ℋ Shell} :
    Ev (1 / 2 ≤ D ∧ -x.1.1 ∈ Icc (1 / 2) 2 ∧ zoomShell D x ∈ tube e.shape) →
    OB 3000 (rescale D v) x 1 ∧
      ∃ a : ℝ, 0 < a ∧ Ev (a ≤ det (rescale D v x))

def gateCurve (g d : ℝ) : Set Plane :=
  {p | p.1 ≤ -1 + d ∧ -p.1 * p.2 = g}

/-- Lift of the perturbed metric locally near the gate, dyadically close to model. -/
structure GateLift (v : DN.Field) (g : ℝ) (d ε : ℋ ℝ) (h : ℋ (X 4 → Mat 4))
    (w : ℋ DN.Field) : Prop where
  sol : Ev (∃ s, IsOpen s ∧ gateCurve g d ⊆ s ∧ Sol 4 w s ∧ Matches w h s)
  close {D : ℋ ℝ} {x : ℋ Shell} :
    Ev (1 / 2 ≤ D ∧ -x.1.1 ∈ Icc (1 / 2) 2 ∧ zoomShell D x ∈ tube (gateCurve g d)) →
    OB 570 (rescale D w - rescale D v) x (ε * D ^ (-3 / 2 : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior
