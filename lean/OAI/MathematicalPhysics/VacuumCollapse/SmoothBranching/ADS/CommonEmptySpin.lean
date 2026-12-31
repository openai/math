module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase

/-!
# Spin conventions, sphere Fourier basis

Interface definitions for the momentum-spinor analysis, spherical harmonics and
free fields in chapter Q of ADS.

## Pauli convention

Ordered Pauli matrices are (σ₃,σ₁,σ₂); cyclic right-handed with σ₃ diagonal
on the fundamental-spin basis. Thus *first* spatial axis is Cartan on the two-spinor.
If a harmonic analysis needs the *third* spatial axis Cartan, one should rotate.
This convention accommodates Minkowski-diamond coordinates (τ,x,y,r) where
the last axis can be reflected via spinor conjugation.

* `Spin.asSpin` on V 4: real-column then imaginary-column. These two columns are
  the two real oscillator species in a wall momentum diamond.
* `Spin.nullVec`: future null four-momentum, energy ‖λ‖²/2.
* `Spin.slash`: Hermitian matrix tI+x·σ; null vectors have matrix λλ†.
* `Spin.pol`: STF spin-two polarization, fourth power of spinor. For north
  momentum (**first** axis), λ=(1,0), it is (e₂+i e₃)^⊗2. Curl eigenvalue positive
  for a plane wave with this momentum (phase temporal `exp(−it p⁰)`).
* `Spin.qmat`: quaternion representation with imaginary units −iσᵢ.

## Three-sphere harmonics

`Spin.sym` is the symmetric power matrix. Its entries are in the normalized basis
with coherent vector
`spinVec z = (sqrt(choose n k) z₀^(n−k) z₁^k)_k`, k=0,…,n. For instance a quaternion
with diagonal matrix (e^(−iθ),e^iθ) has highest-weight coefficient e^(−i n θ) at k=0.
Here n denotes **double** spin.

`S3.psi` gives the resulting scalar basis on the three-sphere with standard (not
probability-normalized) measure.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexConjugate

abbrev CV (n : ℕ) := Fin n → ℂ
abbrev CM (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

namespace Spin

def mat2 (a b c d : ℂ) : CM 2 :=
  Matrix.of (arr2 (arr2 a b) (arr2 c d))

def pauli : Fin 3 → CM 2 :=
  arr3 (mat2 1 0 0 (-1)) (mat2 0 1 1 0) (mat2 0 (-Complex.I) Complex.I 0)

def psigma (v : V 3) : CM 2 :=
  ∑ i, (v i : ℂ) • pauli i

def slash (x : V 4) : CM 2 :=
  (x 0 : ℂ) • (1 : CM 2) + psigma (space x)

/-- Matrix dual for phase: λ†(dual x)λ = 2 p·x. -/
def dual (x : V 4) : CM 2 :=
  (-(x 0 : ℂ)) • (1 : CM 2) + psigma (space x)

def eps : CM 2 := mat2 0 1 (-1) 0

def qmat (q : V 4) : CM 2 :=
  ((reQ q : ℝ) : ℂ) • (1 : CM 2) - Complex.I • psigma (imQ q)

/-- Real spinor columns to complex 2-vector. -/
def asSpin (v : V 4) : CV 2 :=
  arr2 ⟨v 0, v 2⟩ ⟨v 1, v 3⟩

def asReal (z : CV 2) : V 4 :=
  arr4 (z 0).re (z 1).re (z 0).im (z 1).im

def nullVec (z : CV 2) : V 4 :=
  arr4 ((Complex.normSq (z 0) + Complex.normSq (z 1)) / 2)
       ((Complex.normSq (z 0) - Complex.normSq (z 1)) / 2)
       (conj (z 0) * z 1).re
       (conj (z 0) * z 1).im

def spinOne (z : CV 2) (i : Fin 3) : ℂ :=
  z ⬝ᵥ ((eps * pauli i) *ᵥ z)

/-- Spin-two polarization. -/
def pol (z : CV 2) : CM 3 :=
  Matrix.of (fun i j => spinOne z i * spinOne z j)

/-- Species rotation and species reflection on a single leg. -/
def phase (θ : ℝ) (v : V 4) : V 4 :=
  asReal (Complex.exp (Complex.I * θ) • asSpin v)

def flip (v : V 4) : V 4 :=
  arr4 (v 0) (v 1) (-v 2) (-v 3)

/-- Square root binomial normalization. -/
def bin (n : ℕ) (k : Fin (n+1)) : ℝ :=
  Real.sqrt (n.choose k.val)

def spinVec (n : ℕ) (z : CV 2) : CV (n+1) :=
  fun k => bin n k * z 0 ^ (n-k.val) * z 1 ^ k.val

open Polynomial in
/-- The matrix carrying spinVec(z) to spinVec(M z). -/
def sym (n : ℕ) (M : CM 2) : CM (n+1) :=
  Matrix.of (fun i j => (bin n i : ℂ) / bin n j *
    ((C (M 0 0) + C (M 0 1) * X) ^ (n-i.val) *
      (C (M 1 0) + C (M 1 1) * X) ^ i.val).coeff j.val)

end Spin

namespace S3

def spin (n : ℕ) (q : S3) : CM (n+1) :=
  Spin.sym n (Spin.qmat q.1)

abbrev Freq := (n : ℕ) × Fin (n+1) × Fin (n+1)

def deg (a : Freq) : ℕ := a.1

/-- Normalized complex scalar spherical harmonic on the three-sphere. -/
def psi (a : Freq) (q : S3) : ℂ :=
  Real.sqrt (((a.1 : ℝ) + 1) / (2 * Real.pi ^ 2)) * spin a.1 q a.2.1 a.2.2

end S3

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
