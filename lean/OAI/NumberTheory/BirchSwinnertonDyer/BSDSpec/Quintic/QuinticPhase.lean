module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.RingTheory.Trace.Basic


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
open Abelian IntermediateField
open Real (pi)
open scoped ComplexConjugate

namespace Fourier

/-- Exponential with argument 2π/5. -/
def ζ : ℂ := ZMod.stdAddChar (1 : Five)

def k : IntermediateField ℚ ℂ := ℚ⟮ζ⟯

abbrev Index := {j : Five // j ≠ 0}

variable {H : IntermediateField ℚ ℂ} (f : FieldData H)

/-- k(b) = Hk. -/
def compositum : IntermediateField k ℂ := k⟮(f.b : ℂ)⟯

def α : H :=
  3 * f.b + 4 * f.rot 1 f.b - 4 * f.rot 3 f.b - 3 * f.rot 4 f.b

def d (j : Five) : ℂ :=
  ∑ r, ζ ^ (-j * r).val * (f.rot r (α f) : ℂ)

structure FourierOK : Prop where
  root : ζ = Complex.exp (2 * pi * Complex.I / 5)
  integral : IsIntegral ℤ (α f : ℂ)
  trace : Algebra.trace ℚ H (α f) = 0
  degree : Module.finrank k (compositum f) = 5
  basis : ∃ b : Module.Basis Index k (LinearMap.ker (Algebra.trace k (compositum f))),
    ∀ i, ((b i).val : ℂ) = d f i

/-- τ j is the character with value ζ^j on the *inverse* of the
squaring generator, inflated to the absolute group. -/
structure Characters (τ : Five → Representation ℂ (Galois ℚ) ℂ) : Prop where
  action : ∃ ι : H →+* AlgebraicClosure ℚ, ∀ g : Galois ℚ, ∃ r,
    (∀ a, g (ι a) = ι (f.rot r a)) ∧ ∀ j v, τ j g v = ζ ^ (-j * r).val * v
  nonreal : ∀ j, j ≠ 0 → ∃ g, (τ j g 1).im ≠ 0
  artin : ∀ j, IsOpen ((τ j).ker : Set (Galois ℚ))

structure Derivatives (v h : ℝ) (C : Five → ℂ) : Prop where
  formula : ∀ j, j ≠ 0 → C j = 8 * (v:ℂ)^4 * h / 121 * d f j
  ne : ∀ j, j ≠ 0 → C j ≠ 0
  independent : LinearIndependent k (fun i : Index => C i)
  conjugate : ∀ j, j ≠ 0 → C (-j) = conj (C j)
  norm_ratio : ‖C 1‖ / ‖C 2‖ = (11 + 5 * Real.sqrt 5) / 2
  angles (a b c : ℤ) :
    a * (C 1).arg + b * (C 2).arg + c * pi = 0 → a = 0 ∧ b = 0 ∧ c = 0
  ratio : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → (C i / C j).im ≠ 0

end Fourier

open Fourier

/-- Entire twisted L-functions with the indicated derivatives.
At nonzero indices they vanish simply at 1, even after taking
any nontrivial k-linear combination (derivatives are k-linearly independent). -/
def Phase {H : IntermediateField ℚ ℂ} (f : FieldData H)
    (A : Points ℚ) (v h : ℝ) : Prop :=
  EulerOk A ∧ FourierOK f ∧
  ∃ τ, Characters f τ ∧
    ∃ L : Five → ℂ → ℂ,
      (∀ j, ∃ D, P7.IsTwist A (τ j) D ∧ D.Converges ∧
        Differentiable ℂ (L j) ∧ ∀ s : ℂ, 3/2 < s.re → L j s = D.L s) ∧
      (∀ j, j ≠ 0 → L j 1 = 0) ∧
      Derivatives f v h (fun j => deriv (L j) 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
