module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Spectral profiles and helicity

Notation for two kinds of spacetime multipliers:

* scalar spectral function of `(τ,L²)` (where `L²` has eigenvalue `(degree+1)^2`);
* tensor `csp` (and TT / individual helicity projection thereof), from corresponding
  profiles supported away from the temporal axis and the origin.

Smooth symbol estimates on these profiles furnish the symbolic calculus.
See ADS XLocal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ### Helicity matrices -/

/-- Diagonal matrix given by a function of the sign slot. -/
def senseDiag (f : Sense → ℂ) : Matrix WaveIx WaveIx ℂ :=
  .diagonal fun k => f k.1

def senseMat (s : Sense) : Matrix WaveIx WaveIx ℂ :=
  senseDiag fun t => if t = s then 1 else 0

/-- Vector projection onto the complex eigenspace for `i unit(ξ) × ·`,
eigenvalue `s.val`. Used at nonzero ξ. -/
def helVecMat (s : Sense) (ξ : V 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  let n := (Real.sqrt (ξ ⬝ᵥ ξ))⁻¹ • ξ
  .of fun i j =>
    ((if i = j then 1 else 0) - (n i : ℂ) * (n j : ℂ) +
      Complex.I * s.val * cross3 n (Pi.single j 1) i) / 2

/-- Helicity projection, replicated at each sign (used at nonzero ξ). -/
def helMat (s : Sense) (ξ : V 3) : Matrix WaveIx WaveIx ℂ :=
  let P := helVecMat s ξ
  .of fun i j =>
    if i.1 = j.1 then P i.2.1 j.2.1 * P i.2.2 j.2.2 else 0

/-- Transverse traceless projection (used at nonzero ξ). -/
def ttMat (ξ : V 3) : Matrix WaveIx WaveIx ℂ :=
  helMat .pos ξ + helMat .neg ξ

attribute [irreducible] senseDiag helMat

/-- Like `sprojectTT`, but taking a single helicity. -/
def shelOp : Sense → SOp WaveIx WaveIx
  | .pos => jointDegree fun _ m k => if m + 4 = k then 1 else 0
  | .neg => jointDegree fun _ m k => if k + 4 = m then 1 else 0

def helOp (s : Sense) : COp WaveIx WaveIx :=
  fiberOp fun _ => shelOp s

/-! ### Laplacian profiles -/

def lapSize (t z : ℝ) : ℝ := Real.sqrt (1 + t ^ 2 + |z|)

/-- A symbol in temporal frequency and squared spatial frequency. The estimates
are imposed also at negative second argument (only an extension convention). -/
def LapSymbol (b : Budget) (A : Hy ℝ) (m : ℝ) (f : Hy (ℝ → ℝ → ℂ)) : Prop :=
  ∀ t z : Hy ℝ,
    AllJetAt b (A * lapSize t z ^ m)
      (fun h : ℝ × ℝ => f (t + lapSize t z * h.1) (z + lapSize t z ^ 2 * h.2)) 0

def lapOp {I : Type} [Period] (f : ℝ → ℝ → ℂ) : COp I I :=
  MatOp.diag fun p => f (tau p.1.1) (slam p.1.2 ^ 2)

/-! ### Tensor profiles -/

def waveSize (t r : ℝ) : ℝ := Real.sqrt (1 + t ^ 2 + r ^ 2)

/-- A symbol in temporal frequency and spatial frequency magnitude.
Supported away from the temporal axis and the origin. -/
structure WaveSymbol (b : Budget) (A : Hy ℝ) (m : ℝ) (f : Hy (ℝ → ℝ → ℂ)) : Prop where
  supp : ∃ c : ℝ, 0 < c ∧ Ev (∀ t r : ℝ, r < c * waveSize t r → f t r = 0)
  jet (t r : Hy ℝ) :
    AllJetAt b (A * waveSize t r ^ m)
      (fun h : ℝ × ℝ => f (t + waveSize t r * h.1) (r + waveSize t r * h.2)) 0

def waveMat (f : Sense → ℝ → ℝ → ℂ) (p : V 4) : Matrix WaveIx WaveIx ℂ :=
  senseDiag fun s => f s (-p 0) (Real.sqrt (space p ⬝ᵥ space p))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
