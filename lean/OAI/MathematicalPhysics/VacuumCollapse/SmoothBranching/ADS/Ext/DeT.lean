module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot

/-!
# DeTurck gauge operators

Field-level definitions with the partial derivatives of `EE.Spot`.
The dependent variables besides the metric are **covectors**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix
open Cal
open EE (half)
open EE.Spot

variable {F E ι : Type} [Fintype ι] [DecidableEq ι]
variable [Field E] [Algebra ℚ E] [Spots F E]

/-- Contract the two lower Christoffel symbol indices. -/
def trace (u : Matrix ι ι E) (Γ : ι → ι → ι → E) (k : ι) : E :=
  ∑ i, ∑ j, u i j * Γ k i j

variable (Λ : E) (μ : (ι → F) → E)
variable (g bg : (ι → F) → Matrix ι ι E)

/-- Wave map gauge covector relative to bg. -/
def w (x : ι → F) : ι → E :=
  g x *ᵥ trace (g x)⁻¹ (christ g x - christ bg x)

/-- Symmetric covariant derivative, half the Lie derivative of g. -/
def symD (v : (ι → F) → ι → E) (x : ι → F) : Matrix ι ι E :=
  Matrix.of fun i j => half * (nablaCov g v x i j + nablaCov g v x j i)

/-- Reduced Ricci operator with prescribed gauge H. -/
def red (H : (ι → F) → ι → E) (x : ι → F) : Matrix ι ι E :=
  ricci g x - symD g (w g bg - H) x

/-- Gauge term in Einstein density. -/
def gaugeDen (v : (ι → F) → ι → E) (x : ι → F) : Matrix ι ι E :=
  (2 * μ x) • EE.raise (g x)⁻¹ (EE.rev (g x) (g x)⁻¹ (symD g v x))

/-- Reduced Einstein density operator. -/
def redDen (H : (ι → F) → ι → E) (x : ι → F) : Matrix ι ι E :=
  density Λ μ g x - gaugeDen μ g (w g bg - H) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT
