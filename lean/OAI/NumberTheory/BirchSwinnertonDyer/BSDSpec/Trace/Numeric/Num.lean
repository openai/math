module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Analysis.Complex.Circle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric

/-!
## Numerical classes: exterior powers

Via a Betti marking. Use pullback by a matrix, i.e., exterior power
of its transpose, for cohomology in coordinates dual to the marking.
Rational structure, circle action coming from complex structure,
and ℓ-adic realizations via the same Betti marking.
See also `Numeric`.
-/

set_option autoImplicit false

open Abelian Sato Matrix

/-- Degree m cohomology, n period generators. -/
abbrev Coh (n m : ℕ) : Type := ⋀[ℂ]^m (Fin n → ℂ)

variable {n m : ℕ}

def wedge (J : Fin m → Fin n) : Coh n m :=
  exteriorPower.ιMulti ℂ m (fun i => Pi.single (J i) 1)

def rat (n m : ℕ) : Submodule ℚ (Coh n m) :=
  Submodule.span ℚ (Set.range wedge)

def pull (m : ℕ) (R : Matrix (Fin n) (Fin n) ℂ) : Module.End ℂ (Coh n m) :=
  exteriorPower.map m Rᵀ.toLin'

variable {K : Type} [Field K] [Algebra K ℂ] {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}
  (M : Mark A η)

def rotation (z : Circle) : Matrix (Fin M.n) (Fin M.n) ℂ :=
  of fun i j => M.periods.P.coord i ((z : ℂ) • M.periods.P j)

def Hodge (x : Coh M.n m) : Prop :=
  x ∈ rat M.n m ∧ ∀ z, pull m (rotation M z) x = x

/-- Degree m representation (cohomological, no twist). -/
abbrev wedgeRep (v : View) (m : ℕ) : Rho (Galois K) :=
  .of (E := Coh M.n m) {
    toFun g := pull m (M.rho v g⁻¹).val
    map_one' := by simp [pull]; rfl
    map_mul' g h := by
      simp only [pull, _root_.mul_inv_rev, map_mul, Units.val_mul, transpose_mul, toLin'_mul,
        exteriorPower.map_comp]
      rfl
  }

/-- Degree 2j with Tate twist by j. -/
abbrev tateRep (v : View) (j : ℕ) : Rho (Galois K) :=
  (wedgeRep M v (2 * j)).twist (cyclo K v.ℓ ^ j)

/-- Span obtained by taking norms. For open normal H in a profinite group
the quotient is finite; representatives don't matter on fixed vectors. -/
def norms {G : Type} [Group G] [TopologicalSpace G]
    (V : Rho G) (S : Set V) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ (H : OpenNormalSubgroup G), ∃ x ∈ S,
    (∀ g ∈ H, V.ρ g x = x) ∧ y = ∑ᶠ q : G ⧸ H.toSubgroup, V.ρ q.out x}

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric
