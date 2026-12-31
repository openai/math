module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Puffer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar

/-!
# The regular pump: properties independent of the stationary representation

Compare ADS I (regular pump) and construction Y. We state some properties
of the pump directly as a compact spacetime metric in stereographic
coordinates. These are needed even after passing to a diagonal, where using
zoom field algebra to reason about the metric would be less convenient.

The analytic properties here are in the active region; in particular, we
have Euler error smaller than any power, even as measured at the wall.
We also have the exact marking there. Time increases to future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped Real ContDiff Matrix Matrix.Norms.Elementwise

namespace Puffer

/-- Physical representative of a compact metric. -/
def phys (G : Rep) (x : V 4) : Mat 4 4 :=
  (defZ x ^ 2)⁻¹ • G x

/-- Time translate minus the original. -/
def diff (s : ℝ) (G : Rep) (x : V 4) : Mat 4 4 :=
  G (x + tx s 0) - G x

section
variable [Request] [Design] [Moment]

/-- The region where we will use the metric (includes a collar through the wall). -/
def active (x : V 4) : Prop :=
  |x 0| ≤ 20 / m ∧ -(d ^ c 158) ≤ defZ x

/-- Good extension and wall properties. -/
structure Gloss (D : ℝ) (w : V 3) (G : Rep) : Prop where
  smooth : ContDiff ℝ ∞ G
  symm (x) : (G x).IsSymm
  flip (x) : pull (G (tx (x 0) (-sp x))) (-eta 4) = G x
  factor : ∃ f : Rep, ContDiff ℝ ∞ f ∧ ∀ x, active x →
    G x = Collar.shift D w x + defZ x ^ 3 • f x
  radial (x) : active x → defZ x ≤ d ^ c 158 →
    (G x - bg x) *ᵥ tx 0 (sp x) = 0

/-- Solves vacuum with smooth residual. -/
structure WithError (G r : Rep) : Prop where
  smooth (x) : active x → 0 ≤ defZ x → ContDiffAt ℝ ∞ r x
  solves (x) : active x → 0 < defZ x →
    Coord.ricci (phys G) x + (3 : ℝ) • phys G x = defZ x ^ 2 • r x

end

/-- Vacuum up to negligible errors. -/
def Euler [Request] [Design] [Scene] (G : Hy Rep) : Prop :=
  ∃ r : Hy Rep, Ev (WithError G r) ∧ ∀ j k : ℕ,
    Ev (∀ x, active x → 0 ≤ defZ x → jnorm j r x ≤ m ^ k)

end Puffer

open Puffer

variable [Request] [Design] [Scene] [Puffer]

/-- Spacetime properties of the pump. -/
class PufferOK : Prop where
  gloss : Ev (Gloss d0 Puffer.ω g)
  euler : Euler g
  speed : Ev (|d0| + ‖Puffer.ω‖ ≤ M * d ^ (-(c 158 : ℝ)))
  small (j : ℕ) :
    Ev (∀ x, active x → jnorm j (g - bg) x ≤ √M * d ^ (-(c 158 : ℝ) * (j + 1)))
  periodic (j : ℕ) :
    Ev (∀ x, active x →
      jnorm j (diff (2 * π) g) x ≤ M * √M * d ^ (-(c 158 : ℝ) * (j + 1)))
  center (j k : ℕ) :
    Ev (∀ t : ℝ, |t| ≤ 20 / m → jnorm j (diff π g) (tx t 0) ≤ m ^ k)

theorem PufferOK.wall [PufferOK] :
    Ev (∀ x, active x → defZ x = 0 → g x = Collar.shift d0 Puffer.ω x) := by
  apply PufferOK.gloss.mono
  intro i h x hx hz
  obtain ⟨f, -, hg⟩ := h.factor
  rw [hg x hx, hz, zero_pow (by decide : 3 ≠ 0), zero_smul, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
