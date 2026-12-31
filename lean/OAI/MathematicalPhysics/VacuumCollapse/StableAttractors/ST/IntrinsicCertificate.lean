module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREmitter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GlobalW

/-! # Definitions: intrinsic certificate -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

variable (S : ST)

/-- Time-oriented conformal equivalence: a C² diffeomorphism preserving
time orientation and conformal structure. -/
structure Conformal (T : ST) (f : S → T) : Prop where
  emb : S.Embedding T.toAtlas 2 f
  onto : SurjOn f S.pts T.pts
  future : S.PreservesFuture T f
  conformal : ∀ p ∈ S.pts, ∃ c > (0 : ℝ), S.pull T.toAtlas f T.g p = c ^ 2 • S.g p

/-- A singular null ray attaining the minimum diamond exponent. End parameter `b`. -/
structure Minimizer (b : ℝ) (x : ℝ → S) : Prop where
  ray : ∃ a v, S.SingularRay a b x v
  bound : ∀ d > S.W, S.DiamondBound b x d

/-- Same terminal ray (tails agree up to affine normalization). -/
def SameEnd (b : ℝ) (x : ℝ → S) (b' : ℝ) (y : ℝ → S) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x (b - ρ) = y (b' - c * ρ)

/-- Read off a periodic profile along the ray. `ρ` is remaining affine parameter. -/
structure Reads (b : ℝ) (x : ℝ → S) (H : ℝ → ℝ) : Prop where
  continuous : Continuous H
  periodic : ∃ t > 0, Function.Periodic H t
  limit : Tendsto (fun ρ => ρ ^ S.W * S.kretsch (x (b - ρ)) - H (Real.log ρ))
    (𝓝[>] 0) (𝓝 0)

/-- Recovery from the spacetime alone. -/
structure Certificate (R : Record) (b : ℝ) (x : ℝ → S) : Prop where
  exponent : S.W = R.ν
  minimizer : S.Minimizer b x
  unique : ∀ b' y, S.Minimizer b' y → S.SameEnd b x b' y
  profile : ∀ b' y, S.Minimizer b' y →
    (∃ H, S.Reads b' y H) ∧
    (∀ H, S.Reads b' y H → ∃ A > (0 : ℝ), ∃ B : ℝ, ∀ t, H t = A * R.F (t + B))

/-- Determination by time-oriented conformal geometry.
Recover with any regular Ricci-flat representative. -/
structure Intrinsic (R : Record) (e : Emitter S) : Prop where
  here : S.Certificate R e.life e.x
  any : ∀ T : ST, T.Regular 4 → T.Open → T.Vacuum 0 →
    ∀ f, S.Conformal T f →
      (∃ c, S.Homothety T c f) ∧ T.Certificate R e.life (f ∘ e.x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
