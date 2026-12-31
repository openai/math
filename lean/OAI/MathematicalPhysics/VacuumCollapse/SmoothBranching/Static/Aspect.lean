module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs

/-!
# Coulomb aspect at a static end

Compare Zc6.1–2, in particular the Schwarzschild tail convention. We give
the pertinent components of *divided Weyl* at scri in any gauge; these formulas
don't require matching a particular cut or transverse vector to a Bondi frame.

Input: at a regular zero of the scale, the interior is static in some chart.
`p` maps into the standard static chart, with relative scale `q`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

set_option autoImplicit false
@[expose] public section

open Filter
open scoped Topology

structure EndAt (m : ℝ) (p : V 4 → V 4) (q : V 4 → ℝ) (g : V 4 → Mat 4 4)
    (Ω : V 4 → ℝ) (d : V 4 → T4 4) (x : V 4) : Prop where
  cd_p : ContDiffAt ℝ 3 p x
  cd_q : ContDiffAt ℝ 2 q x
  metric : Coord.IsMetricAt 2 g x
  cd_Ω : ContDiffAt ℝ 1 Ω x
  cont_d : ContinuousAt d x
  zero : Ω x = 0
  regular : fderiv ℝ Ω x ≠ 0
  zone : Zone m (p x)
  pos : 0 < q x
  static : ∀ᶠ z in 𝓝 x, 0 < Ω z → Ω z = q z * Far.y (p z) ∧
    g z = q z ^ 2 • Coord.pullback p (h m) z ∧ Coord.weyl g z = Ω z • d z

class AspectTheory : Prop where
  electric {m p q g Ω d x} (he : EndAt m p q g Ω d x) (N : V 4) :
    eval4 (d x) (Coord.gradUp g Ω x) N (Coord.gradUp g Ω x) N =
      -2 * m / q x ^ 3 * (fderiv ℝ Ω x N)^2
  magnetic {m p q g Ω d x} (he : EndAt m p q g Ω d x) (N : V 4)
      {e f : V 4} (he' : fderiv ℝ Ω x e = 0) (hf : fderiv ℝ Ω x f = 0) :
    eval4 (d x) (Coord.gradUp g Ω x) N e f = 0

namespace EndAt
export AspectTheory (electric magnetic)
end EndAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static
