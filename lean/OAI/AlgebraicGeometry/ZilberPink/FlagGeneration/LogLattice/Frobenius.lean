module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericPunctures
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.MatrixExtension
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.ExponentialGauge

/-!
# Canonical witnesses at the punctures
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

variable {s : P.Strip}

/-- Ordinary after infinity shift. -/
def Ordinary (p : P.H.Pt) (V : Coeff s.total.H n) (δ : n → ℤ) : Prop :=
  ∀ a, Over s p (fun z => (q z)⁻¹) a → (∀ᶠ z in high, ContinuousAt a z) →
    let U (z) := V.P (a z) * gradeUnit δ (qUnit z)⁻¹
    Ext (fun z => (U z).val) ∧ Ext (fun z => ((U z)⁻¹).val)

/-- Compare with exponential gauge with given exponent matrix. -/
def Frobenius (p : P.H.Pt) (V : Coeff s.total.H n) (c : ℂ)
    (R : Matrix n n ℂ) (D : ℂ → Matrix n n ℂ) : Prop :=
  ∀ a, Over s p (fun z => c + q z) a → (∀ᶠ z in high, ContinuousAt a z) →
    ∃ F : ℂ → GL n ℂ,
      (∀ z, HasDerivAt (fun w => (F w).val) ((F z).val * (tau • R)) z) ∧
        ∀ᶠ z in high, (V.P (a z)).val = (F z).val * D z

structure RangeSpec (R : Matrix n n ℂ) (b : ℂ) : Prop where
  clean : b = 0 → ∃ f : ℚ[X], Strict f ∧ aeval R f = 0
  other : b ≠ 0 → IsNilpotent R

structure Initial (p : P.H.Pt) (V : Coeff s.total.H n) (c b : ℂ)
    (R : Matrix n n ℂ) (D : ℂ → GL n ℂ) : Prop extends RangeSpec R b where
  frob : Frobenius p V c R (fun z => (D z).val)
  mer : ∃ N : ℕ, Ext (fun z => q z ^ N • (D z).val)
  mer_inv : ∃ N : ℕ, Ext (fun z => q z ^ N • ((D z)⁻¹).val)
  ext : b ≠ 0 → Ext (fun z => (D z).val)
  ext_inv : b ≠ 0 → Ext (fun z => ((D z)⁻¹).val)
