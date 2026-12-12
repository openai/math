module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detector
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ReturnContext

/-!
# Output for low loci

Constraint comparison and rich dyadic orbits with low costs. The latter is in
terms of orbit spacing as in `OAI.NumberTheory.Transcendence.IteratedPeriods.N.Orbit.Cert`; here we also select
translates amounting to a lattice basis. See
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

section

variable {J : Type} [DecidableEq J] [Fintype J] {A : Type*} [Monoid A]

/-- Orbit-basis matrix: columns are translates; span all translates dyadically. -/
structure TranslateColumns (ρ : A →* GL J ℤ_[2]) (v : J → ℤ_[2])
    {q : ℕ} (B : Matrix J (Fin q) ℤ_[2]) : Prop where
  hit (j) : ∃ a, (ρ a).val *ᵥ v = B.col j
  spans (a) : ∃ x, B *ᵥ x = (ρ a).val *ᵥ v

-- `TranslateColumns` is used with the following extra condition.
def MinorBound {q : ℕ} (B : Matrix J (Fin q) ℤ_[2]) (D : ℝ) : Prop :=
  ∃ p : Fin q ↪ J, 1 ≤ D * ‖(B.submatrix p id).det‖

end

section

variable {n : Type} [DecidableEq n] [Fintype n] {A : Type*} [Monoid A]
variable (G : Subgroup (GL n ℂ)) (e : TensorExpr)

def orbitDim (v : e.idx n → ℂ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range fun g : G => (e.eval g).val *ᵥ v))

structure OrbitEstimate (ρ : A →* GL (e.idx n) ℤ_[2]) (H : ℝ) : Prop where
  base : 1 ≤ H
  keeps (v) : FixesTensor G e v ↔
    ∀ a, (ρ a).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v
  short : Short G e H
  rays (v : e.idx n → ℤ) :
    ∃ (q : ℕ) (B : Matrix (e.idx n) (Fin q) ℤ_[2]),
      TranslateColumns ρ (Int.cast ∘ v) B ∧ orbitDim G e (Int.cast ∘ v) ≤ q ∧
      MinorBound B (allowance (Fintype.card (e.idx n)) (H + ‖v‖))

end

abbrev OrbitBounds {i : FI} (X : AffineSystem i) {Z : Hall}
    (f : Pass Z X.H) (m : Z.Mark) (e : TensorExpr) (H : ℝ) : Prop :=
  OrbitEstimate (X.V.fiber (f.lift m)).mt e (gammaOn X f e) H

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
