module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalScri

/-!
# Mild conormal condition and its geodesic endpoint consequences
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section

namespace SmoothBranching.Cau.Plus.Collar
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

variable {N : Mfd 4}

/-- On physical side the mixed second derivatives are bounded (at least one direction
tangential). -/
def Cross (H : V 4 → Mat 4 4) (x : V 4) : Prop :=
  ∃ C : ℝ, ∀ᶠ y in 𝓝 x, 0 < y 0 →
    ContDiffAt ℝ 2 H y ∧ ∀ v w : V 4, v 0 = 0 →
      ‖fderiv ℝ (fderiv ℝ H) y v w‖ ≤ C * ‖v‖ * ‖w‖

structure Sound (c : Collar N) : Prop extends c.Good where
  reg : ∃ U, c.D ⊆ U ∧ c.h.Regular 1 U
  mixed : ∀ x ∈ c.D \ c.P, ∃ e, c.Chart x e ∧ Cross (c.h.inChart e).mat (e x)

/-- If a future causal geodesic tends to the boundary, it is lightlike and complete,
and there is a timelike signal to any later point on the generator. -/
def Arrivals (c : Collar N) : Prop :=
  ∀ p : Tangent N, p.base ∈ c.P → c.g.IsCausal p →
    ∀ x ∈ c.D \ c.P, Tendsto (c.g.pos c.P p) (upperEnd (c.g.life c.P p)) (𝓝 x) →
      Light c.g p ∧ Ici 0 ⊆ c.g.life c.P p ∧
      ∀ y, c.h.Causal c.D x y → x ≠ y → c.h.Chron c.D p.base y

end SmoothBranching.Cau.Plus.Collar

namespace BlackHoleFormation
open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus

class ArrivalsAPI : Prop where
  arrivals {N : Mfd 4} {c : Collar N} : c.Sound → c.Arrivals
  ruling {N : Mfd 4} {c : Collar N} {s : Bondi N} :
    c.Good → (∃ U, c.D ⊆ U ∧ c.h.Regular 1 U) → s.Frame c →
      ∀ ⦃p q⦄, p ∈ s.dom → q ∈ s.dom → c.h.Causal c.D (s.e p) (s.e q) →
        p.2 = q.2 ∧ p.1 ≤ q.1

end BlackHoleFormation

end

end OAI.MathematicalPhysics.VacuumCollapse
