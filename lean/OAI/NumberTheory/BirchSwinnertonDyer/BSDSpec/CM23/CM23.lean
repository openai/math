module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.CM23
open Elliptic

def W (d : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -(d:ℚ)^2, 0⟩
abbrev E := W 34
abbrev T := W 4658

open WeierstrassCurve.Affine

def P : MW E := .some (-2) 48 (by norm_num [nonsingular_iff, equation_iff, E, W])
def Q : MW E := .some (-16) 120 (by norm_num [nonsingular_iff, equation_iff, E, W])

def D : ℝ := regulator E ![P,Q]

def constant : ℝ := Real.Gamma (1/4)^2 / Real.sqrt (68 * Real.pi)

/-- Some common data on the two minimal equations. -/
structure Data (d : ℕ) (Ω : ℝ) : Prop where
  elliptic : (W d).IsElliptic
  minimal : Minimal (W d)
  torsion : Nat.card (torsion (W d)) = 4
  tamagawa (p : Nat.Primes) : tamagawa (W d) p = if p.val ∣ d then 4 else 1
  period (x) : IsPeriod (W d) x ↔ x = Ω

def LFunction (X : WeierstrassCurve ℚ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ s : ℂ, 3/2 < s.re → f s = X.LSeries s

open scoped Classical in
structure Result : Prop where
  e : Data 34 constant
  t : Data 4658 (constant / Real.sqrt 137)
  basis : IsBasis E ![P,Q]
  rank_zero : Nat.card (MW T) = 4
  sha_e : Nat.card (Sha E) = 1
  sha_t : Nat.card (Sha T) = 16
  killed (c : Cochain T) (h : IsSha T c) :
    ∃ x : Points T (AlgebraicClosure ℚ), ∀ σ, c σ + c σ = act ℚ σ x - x
  bound : 4 < D
  values :
    ∃ f g, LFunction E f ∧ LFunction T g ∧
      analyticOrderAt f 1 = 2 ∧ analyticOrderAt g 1 = 0 ∧
      iteratedDeriv 2 f 1 / (2 * D) = constant ∧
      constant = (Real.sqrt 137 : ℂ) / 64 * g 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.CM23
