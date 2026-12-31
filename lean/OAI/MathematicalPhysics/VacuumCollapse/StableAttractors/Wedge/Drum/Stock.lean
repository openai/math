module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

/-!
# Slice test for graph guards

The test asks for a Taylor polynomial of the metric at the axis
with aligned jets through the required order. The metric value being
tested is allowed to have an error from this polynomial. We don't
even require that the polynomial come from the same field, or impose
symmetry on it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl

/-- Allowed pointwise error in the Taylor approximation of the metric. -/
def allowance (D : Drum) (c : Source.Config) (p : X 4) : ℝ :=
  ‖D.rel p‖ ^ (c.N+1) + (|D.v p| + D.ρ p) ^ (1 + 0.3 * αs D.b 0)

/-- Aligned Taylor approximation in a gauge. -/
def Stock (G : Gauge) (c : Source.Config) (D : ℋ Drum)
    (m : ℋ (Mat 4)) (p : ℋ (X 4)) : Prop :=
  ∃ g : ℋ (X 3 → Mat 4),
    Ev (CAt (c.N+1) g focus ∧ skew c D.b g = 0) ∧
    G.Dom (tape (c.N+1) g focus) 1 ∧
    G.Dom (m - (tape (c.N+1) g focus).eval (D.rel p)) (D.allowance c p)

/-- Conditional version: only above lower graph and tiny relative to gauge. -/
def Supply (G : Gauge) (c : Source.Config) (D : ℋ Drum)
    (m : ℋ (Mat 4)) (p : ℋ (X 4)) : Prop :=
  ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖ → Ev (D.lo (D.θ p) ≤ D.v p) →
  Stock G c D m p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
