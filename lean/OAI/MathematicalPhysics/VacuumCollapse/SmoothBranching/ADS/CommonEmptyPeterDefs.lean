module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar

/-!
# Scalar spectra: definitions

Spatial spectral projectors on S³ (unit quaternions; angular
degree n) and S² (Legendre projectors); sine operator on S³ for
wave propagation. See ADS qres and qecho for wave applications.

Integrals use **probability**. Vector-valued versions below make
sense in real Banach spaces. For applications to matrices, as
usual the sup norm is convenient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace S3

/-- The spin n/2 character. -/
def character (n : ℕ) (q : S3) : ℝ :=
  (spin n q).trace.re

/-- Kernel of the scalar degree n projector (S³). -/
def kernel (n : ℕ) (p q : S3) : ℝ :=
  (n + 1 : ℝ) * character n (q⁻¹ * p)

/-- Scalar degree n projector on S³. -/
def project (n : ℕ) (f : S3 → E) (p : S3) : E :=
  ∫ q, kernel n p q • f q ∂prob3

def HasDegree (n : ℕ) (f : S3 → E) : Prop :=
  Continuous f ∧ project n f = f

/-- Finite spectral support through degree n. -/
def Through (n : ℕ) (f : S3 → E) : Prop :=
  Continuous f ∧ (∑ k ∈ Finset.range (n+1), project k f) = f

def lap (f : S3 → E) : S3 → E :=
  ∑ i, Qderiv i (Qderiv i f)

/-- An approximate identity: nonnegative, average one, of degree ≤ n. -/
def approx (n : ℕ) (p : S3) : ℝ :=
  (1 + z p)^n / ∫ q, (1 + z q)^n ∂prob3

/-- Scalar Fourier coefficients (complex). -/
def hat (n : ℕ) (f : S3 → ℂ) : CM (n+1) :=
  of fun i j => ∫ q, conj (spin n q i j) * f q ∂prob3

/-- Synthesis from the coefficients in `hat`. -/
def synth (n : ℕ) (A : CM (n+1)) (q : S3) : ℂ :=
  (n + 1 : ℂ) * ∑ i, ∑ j, A i j * spin n q i j

/-- Sine propagator for the conformal wave operator
`∂t² − lap + 1` on the Einstein cylinder. -/
def sine (t : ℝ) (f : S3 → E) (p : S3) : E :=
  Real.sin t • ∫ n, f (polar (-t) n * p) ∂prob2

def slopeSine (t : ℝ) (f : S3 → E) (p : S3) : E :=
  deriv (fun s => sine s f p) t

end S3

namespace S2

/-- Distinguished point for Hopf (first axis, matching the
Pauli conventions). -/
def pole : S2 :=
  ⟨Pi.single 0 1, by simp⟩

/-- Legendre polynomials, normalized to one at one. -/
def legendrePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n+2 =>
    (n+2 : ℝ)⁻¹ • ((2*n+3 : ℝ) • (Polynomial.X * legendrePoly (n+1)) -
      (n+1 : ℝ) • legendrePoly n)

attribute [irreducible] legendrePoly

def legendre (n : ℕ) (t : ℝ) : ℝ :=
  (legendrePoly n).eval t

def kernel (n : ℕ) (x y : S2) : ℝ :=
  (2*n+1 : ℝ) * legendre n (x.1 ⬝ᵥ y.1)

/-- Scalar degree n projector on S². -/
def project (n : ℕ) (f : S2 → E) (x : S2) : E :=
  ∫ y, kernel n x y • f y ∂prob2

def HasDegree (n : ℕ) (f : S2 → E) : Prop :=
  Continuous f ∧ project n f = f

def lap (f : S2 → E) : S2 → E :=
  ∑ i, Rderiv i (Rderiv i f)

end S2

/-- Hopf map using quaternion rotations. -/
def S3.hopf (q : S3) : S2 :=
  S2.rotate q S2.pole

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
