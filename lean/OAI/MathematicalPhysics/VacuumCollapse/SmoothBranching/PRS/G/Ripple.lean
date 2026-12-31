module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CapWing

/-!
# Varying pairs of labels

For the independent limits corollary. We use this for a divided
differences statement in the quiet cap construction; cf. PRS V.C(e).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- A pair of labels evolving from a common root. We will follow
divided differences as the scale t tends to zero along l. -/
structure Ripple (ι : Type) where
  l : Filter ι
  t : ι → ℝ
  p : ι → Pair
  q : ι → Pair
  root : Pair

namespace Ripple

variable {ι : Type}

abbrev Varies {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Ripple ι) (f : Pair → E → F) (d : E → F) (x : E) :=
  SecantAt ∞ a.l a.t (f ∘ a.p) (f ∘ a.q) (f a.root) d x

/-- Divided differences of chamber metric tend to h. -/
structure Start {X : Type} (a : Ripple ι) (r : Raw X) (T : ℝ)
    (h : V 4 → Mat 4 4) : Prop where
  left : Tendsto a.p a.l (𝓝 a.root)
  right : Tendsto a.q a.l (𝓝 a.root)
  step : SecantStep a.l a.t
  varies (z) : z ≠ 0 → rad z < T → a.Varies (r.g ∘ r.label) h z

/-- Divided differences for cap fields tend to v at z. -/
structure Shake (a : Ripple ι) (w : Pair → CapWing) (v : Cartan.Cap) (z : V 4) : Prop where
  metric : a.Varies (fun i => (w i).c.g) v.g z
  scale : a.Varies (fun i => (w i).c.Ω) v.Ω z

end Ripple

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
