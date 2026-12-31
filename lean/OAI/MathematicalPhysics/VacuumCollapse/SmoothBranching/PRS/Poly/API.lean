module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Polynomial section criterion

For extracting news prescriptions on the Hilbert cube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Poly

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology

abbrev Panel := ℕ → Set.Icc (-1 : ℝ) 1

variable {I : Type}

/-- A condition phrased only in terms of secants. -/
def Immersed (f : Panel → I → ℝ) : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (p q v : ι → Panel) (t : ι → ℝ) (x d : Panel),
    Tendsto p l (𝓝 x) → Tendsto q l (𝓝 x) → Tendsto v l (𝓝 d) → Tendsto t l (𝓝 0) →
    (∀ᶠ k in l, 0 < t k ∧ ∀ n, (q k n : ℝ) = (p k n : ℝ) + t k * (v k n : ℝ)) →
    (∃ n, (d n : ℝ) ≠ 0) →
    ∃ y : I → ℝ, y ≠ 0 ∧ Tendsto (fun k => (t k)⁻¹ • (f (q k) - f (p k))) l (𝓝 y)

class API : Prop where
  extract {I : Type} {f : Panel → I → ℝ} (hc : Continuous f) (hi : Immersed f) :
    ∃ (g : Panel → Panel) (P : ℕ → MvPolynomial I ℝ),
      Continuous g ∧ ∀ x n, MvPolynomial.eval (f (g x)) (P n) = (x n : ℝ)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Poly
