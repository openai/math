module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Side
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs

/-!
# Flat cylinder vacuum

Paper II, flat reference Neumann operators. Scalar symbols in the
axial Fourier variable `k`, for a single angular harmonic `exp(imθ)`.

The input convention is *reduced*: at `m=0` the radial Neumann datum
is ∂z n and not n, where n is the input. Likewise potential traces
are reduced: they are mapped by ∂z at `m=0`. These choices desingularize
both factors of the double pole in the interior Neumann problem.
We put zero Dirichlet data at an arbitrarily large radius `R` in the
exterior problem. We smooth the operators by cutting symbols off at a
large bandwidth `Λ`; we recover exact formulas below that band, on
thin collars through the interface.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Flat
open Analysis.AsymptoticField

variable [Scale]

namespace Bessel

def c (t : 𝓡) : 𝓡 := 2 * t / (1 + t^2)
def s (t : 𝓡) : 𝓡 := (1 - t^2) / (1 + t^2)

/-- Divided regular modified Bessel branch (argument squared).
We extract a growing exponential to stay representable.
Rational coordinates `(c,s)` integrate over a semicircle. -/
def J (l : ℕ) (q b : 𝓡) : 𝓡 :=
  intervalIntegral (-1) 1 fun t =>
    (cexp (csqrt q * c t - b) * cre (wave (csqrt (-q) * c t))) *
      s t ^ (2*l) / (1 + t^2)

/-- Soft frequency size. -/
def w (k : 𝓡) : 𝓡 := csqrt (1 + k^2)

/-- Normalized wall value. -/
def j (l : ℕ) (k : 𝓡) : 𝓡 := J l (k^2) (w k)

/-- Logarithmic derivative of the regular radial solution. -/
def P (l : ℕ) (k : 𝓡) : 𝓡 :=
  l + k^2 * j (l+1) k / ((2*l+1 : 𝓡) * j l k)

/-- Interior radial dependence normalized to one at the wall,
with harmonic polynomial prefactor removed. -/
def iFun (l : ℕ) (Y k : 𝓡) : 𝓡 :=
  J l (k^2 * (2*Y)) (w k) / j l k

/-- Ratio of values of the regular solution at radii r and t. -/
def ratio (l : ℕ) (k r t : 𝓡) : 𝓡 :=
  cexp (w (k*r) - w (k*t)) * ((r/t)^l * (j l (k*r) / j l (k*t)))

/-- Variation of parameters integral for the exterior branch. -/
def W (l : ℕ) (R k r : 𝓡) : 𝓡 :=
  intervalIntegral r R fun t => ratio l k r t ^ 2 / t

/-- Exterior radial dependence (ordinary Neumann normalization). -/
def oFun (l : ℕ) (R r k : 𝓡) : 𝓡 :=
  ratio l k 1 r * W l R k r / (P l k * W l R k 1 - 1)

end Bessel
open Bessel

/-- Bore DtN symbol. -/
def imp (m : ℤ) : 𝓡 → 𝓡 := P m.natAbs

/-- Potential trace symbol, reduced on both sides at m=0. -/
def wallSym (s : Side) (R : 𝓡) (m : ℤ) (k : 𝓡) : 𝓡 := match s with
  | .inner => if m = 0 then -(j 0 k / j 1 k) else (imp m k)⁻¹
  | .outer => (if m = 0 then -(k^2) else 1) * oFun m.natAbs R 1 k

/-- Radial amplitude in Y=r²/2.

* Inner m≠0: potential is harmonic transverse polynomial times this.
* Inner m=0: Y times this gives a stream function (axial velocity =
  Y derivative, radial velocity = -1/r times axial derivative).
* Outer m≠0: potential is angular harmonic times this.
* Outer m=0: potential is axial derivative of this.
-/
def ampSym (s : Side) (R : 𝓡) (m : ℤ) (Y k : 𝓡) : 𝓡 := match s with
  | .inner =>
    if m = 0 then -2 * iFun 1 Y k
    else iFun m.natAbs Y k / imp m k
  | .outer => oFun m.natAbs R (csqrt (2*Y)) k

/-- Cutoff symbol for wall trace. Use with `cmul`. -/
def wall (s : Side) (R Λ : 𝓡) (m : ℤ) (k : 𝓡) : 𝓒 :=
  (ccut Λ k * wallSym s R m k : 𝓡)

/-- Cutoff symbol for radial amplitude. Use with `cmul`. -/
def amp (s : Side) (R Λ : 𝓡) (m : ℤ) (Y k : 𝓡) : 𝓒 :=
  (ccut Λ k * ampSym s R m Y k : 𝓡)

/-- Size hypotheses for the two cutoffs. -/
structure Good (R Λ : 𝓡) : Prop where
  posR : 0 < R
  largeR : 1 < ‖R‖
  posΛ : 0 < Λ
  largeΛ : 1 < ‖Λ‖

/-- Y-domain of regularity. -/
def tube (s : Side) (R Λ : 𝓡) : Set 𝓡 := match s with
  | .inner => Set.Ioo (-1) (1/2 + Λ⁻¹)
  | .outer => Set.Ioo (1/2 - Λ⁻¹) (R^2 / 2)

end HarmonicTransfer.Flat

end

end OAI.MathematicalPhysics.NavierStokes
