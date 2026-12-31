module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadTorus

/-!
# Linear tools for Galerkin solves (definitions)

We use total linear maps for convenience. Extend Fourier analysis and
synthesis linearly; this is arbitrary off the continuous fields resp.
summable Fourier coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

variable {d : ℕ}

/-- A linear extension of Fourier analysis. -/
def linearFc (d : ℕ) : (X d → ℂ) →ₗ[ℂ] (Z d → ℂ) :=
  Classical.epsilon fun L => ∀ f, Continuous f → L f = fc f

/-- A linear extension of Fourier synthesis. -/
def linearSyn (d : ℕ) : (Z d → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  Classical.epsilon fun L => ∀ u, Summable u → L u = syn u

/-- Fourier multiplier extended linearly to all fields. -/
def multiplier (m : Z d → ℂ) : (X d → ℂ) →ₗ[ℂ] X d → ℂ :=
  linearSyn d ∘ₗ LinearMap.mulLeft ℂ m ∘ₗ linearFc d

/-- Fourier differentiation multiplier symbol. -/
def pdSym (i : Fin d) (k : Z d) : ℂ := Complex.I * lat k i

/-- Fourier differentiation. -/
def pdOp (i : Fin d) : (X d → ℂ) →ₗ[ℂ] X d → ℂ :=
  multiplier (pdSym i)

/-- Fourier projection to a set. -/
def project (s : Set (Z d)) : (X d → ℂ) →ₗ[ℂ] X d → ℂ :=
  multiplier (s.indicator (fun _ => 1))

open Classical in
/-- Inverse of identity minus a linear map, or zero if not invertible. -/
def loop {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  let S : V →ₗ[ℂ] V := LinearMap.id - T
  if h : Function.Bijective S
    then (LinearEquiv.ofBijective S h).symm.toLinearMap
    else 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
