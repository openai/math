module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Coefficients
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian

/-!
# Generic puncture behavior for constructing split logarithmic lattice
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter

variable (s : P.Strip)

def Over (p : P.H.Pt) (y : ℂ → ℂ) (a : ℂ → s.total.H.Mark) : Prop :=
  ∀ᶠ z in high,
    s.base.pt (s.total.H.loc (a z)) = p ∧ s.total.H.eval (a z) s.z = y z

/-- Tested over a generic parameter only:
at clean punctures (h=0) require monodromy has no eigenvalue 1;
at others polylog growth in given frame; at infinity trivial
monodromy and polylog growth after shifting. -/
structure Test (V : Coeff s.total.H n) (h : P.A[X]) (δ : n → ℤ)
    (p : P.H.Pt) : Prop where
  clean (c : ℂ) (hc : (h.map p.toRingHom).eval c = 0)
    (a M) (m : Meridian V.toArithmeticSystem a M) (e : Over s p (fun z ↦ c + q z) a) :
    IsUnit (M.val - 1)
  other (c : ℂ) (hc : (s.eval p).eval c = 0) (ho : (h.map p.toRingHom).eval c ≠ 0)
    (a M) (m : Meridian V.toArithmeticSystem a M) (e : Over s p (fun z ↦ c + q z) a) :
    Polylog (fun z ↦ V.P (a z))
  infinity (a M) (m : Meridian V.toArithmeticSystem a M)
    (e : Over s p (fun z ↦ (q z)⁻¹) a) :
    M = 1 ∧ Polylog (fun z ↦ V.P (a z) * gradeUnit δ (qUnit z)⁻¹)
