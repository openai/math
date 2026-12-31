module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Axis

/-!
# Preparing the global coordinates

After inserting each core into the ends, lowering the bent seam to
a common slice, record the precise behavior at this slice and near
the core, and a radial monotonicity property of the null boundary.
We'll use this preparation in the construction of cylinder gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {X : Type}

/-- Time stretch at the core, changing signed physical into outward cap
coordinates. Recall we scale spatial coordinates even in the cap
chart, but cap time itself doesn't change scale. -/
def stamp (m : ℝ) (b : Bool) (p : V 4) : V 4 := tx (m * (sign b * p 0)) (sp p)

/-- Extra properties of the caps before threading. In the interior part
of the seam (radius ≤ R), it *is* the time-zero surface. On the outer
part we use static alignment. -/
structure Prepared [TopologicalSpace X] (a : Car X) (r : Raw X) : Prop where
  ready : a.Ready r
  center (b) : ∀ᶠ p in 𝓝 0, ∀ x, (a.cap b x).c.Ω p = 1
  zoom (b) : ∀ᶠ p in 𝓝 0, ∀ x, p ≠ 0 ∨ x ∈ r.regular →
    Coord.pullback (stamp a.m b) (a.cap b x).c.physical p = r.g x (a.m • p)
  inner (b : Bool) (x y) : rad y ≤ a.R → y ≠ 0 ∨ x ∈ r.regular →
    Coord.sliceData (a.cap b x).c.physical 0 y =
      (if b then a.data x else (a.data x).flipK) y
  common (i j y) : y ≠ 0 → a.data (r.label i) y = a.data (r.label j) y
  axis (b x) : Quiet.AxisStar a.R (a.cap b x).c (a.cap b x).K (a.cap b x).v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet
