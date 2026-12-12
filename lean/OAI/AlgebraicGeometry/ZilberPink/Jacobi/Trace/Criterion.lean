module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Infinitesimal trace rigidity criterion

Used in a shortcut to arithmetic descent of de Rham connections in our
version of Zilber–Pink §P. In the application, H is a group of rational Hecke
elements. On an open set where these are elliptic, geometric fixed points
imply a trace vanishing condition on the cocycle of an infinitesimal
deformation. This forces the cocycle to be inner.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open Filter _root_.Topology Matrix

/-- If H locally dense in a connected (or almost connected) group with
a generating matrix representation r, any crossed hom B into matrices
is coboundary provided tr(B(g)r(g)) vanishes on some nonempty open set. -/
def TraceRigid : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (E : Set G)
    (n : Type) [DecidableEq n] [Fintype n] (r : G →* Matrix n n ℂ)
    (B : H → Matrix n n ℂ),
    1 ∈ E → IsPreconnected E → E ⊆ closure (H : Set G) →
    (∀ g ∈ H, ∃ k : ℕ, 0 < k ∧ g ^ k ∈ E) →
    Continuous r → Submodule.span ℂ (r '' E) = ⊤ →
    (∀ g h : H, B (g*h) = B g + r g * B h * r ((g : G)⁻¹)) →
    (∃ h : H, ∀ᶠ g in 𝓝 h, trace (B g * r g) = 0) →
    ∃ X, ∀ g : H, B g = X - r g * X * r ((g : G)⁻¹)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
