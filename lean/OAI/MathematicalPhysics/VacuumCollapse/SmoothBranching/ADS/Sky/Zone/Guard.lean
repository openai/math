module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastSkyFormed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.World

/-!
# Safety of the all-time exterior chart

Near a fixed annulus a little inside radius 2 we have a barrier
and trapped spheres, uniform in time. Outside this barrier,
causal geodesics on bounded affine intervals cannot escape to
the future end of the chart. The geometric completeness conclusion
will use both this and the global structure of the developments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Zone

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Ultra Align
open scoped Real

def χ (p : V 4) : ℝ := rad (sp p)

variable [Request] [Design]

abbrev compact (g : V 4 → Mat 4 4) := (Canvas.wall 1 g).h.reverse

abbrev physical (g : V 4 → Mat 4 4) := (Canvas.wall 1 g).g.reverse

/-- Cylinder of round spheres in the macro chart. -/
def roundSphere (R s : ℝ) (θ : sph 2) := tx s (R • θ.val)

section
variable [Moment]

def low (δ : ℝ) : ℝ := m * (2 - δ / 3)
def mid (δ : ℝ) : ℝ := m * (2 - δ / 4)
def high (δ : ℝ) : ℝ := m * (2 - δ / 8)

structure Guard (δ : ℝ) (g : V 4 → Mat 4 4) : Prop where
  barrier {p : V 4} (hp : χ p ∈ Icc (low δ) (high δ)) :
    (compact g).TemporalAt (-χ) p
  trap (s : ℝ) :
    TrappedSphere (physical g) (roundSphere (mid δ) s)
  ceiling {a b : ℝ} {γ : ℝ → Tangent (flat 4)} :
    a < b → (physical g).GeoOn γ (Ioo a b) →
    (∀ t ∈ Ioo a b, (physical g).IsCausal (γ t)) →
    (∀ t ∈ Ioo a b, χ (γ t).base ∈ Ico (high δ) (π / 2)) →
    ∃ L : ℝ, ∀ t ∈ Ioo a b, L ≤ (γ t).base 0

end

class GuardAPI [Scene] [Arenas] : Prop where
  cap : Ev (Guard Arenas.δ arena.cap)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Zone
