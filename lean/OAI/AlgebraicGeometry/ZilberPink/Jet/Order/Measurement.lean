module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Length

/-!
# Profile and optical maps
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Availability Matrix
variable [M : World] [Arith M]

variable {T W E : Type} [Fintype T] [Fintype W] [Fintype E]
    [DecidableEq T] [DecidableEq W] [DecidableEq E]

/-- Size conditions for template active flag at center. -/
structure Peak (L n : ℕ) (F : ModuleFlag (★ ℂ) T) : Prop where
  fits : Fits (L+n) F
  full : F L = ⊤

/-- Case bounds, independent of jet depth except in top active levels. -/
structure Profile (k : ★ ℝ) (L n : ℕ) (X : Case T) : Prop where
  active : Peak L n X.F
  asleep : Fits L X.G
  cost : Both (Cost k L) X.D

abbrev ScaleError (k : ★ ℝ) := swell k (1/2 : ★ ℝ)
abbrev Soft (k : ★ ℝ) := Poly (ScaleError k)

/-- Integral optical filter, and witness for hitting p at highest active step.
Actual pump slot costs: W ⊕ E is W ⊕ (R ⊗ Y).
The filter sends (b, w, e) to (w, e - b ⊗ y). Pump sends (1,b) to
(b,p,b ⊗ y). Its witness column is (1,b) for particular controller b. -/
structure FlagMaps (k : ★ ℝ) (L n : ℕ)
    (r : ℕ) (R : Type) [Fintype R]
    (F : ModuleFlag (★ ℂ) T)
    (valve : Matrix (W ⊕ E) T (★ ℤ)) (p : Matrix W Unit (★ ℤ)) : Prop where
  cost : MaxEntry (Cost k L) (valve.map zReal)
  upper :
    ∃ ret : Matrix W (W ⊕ E) (★ ℂ),
      ret * matInl W E (★ ℂ) = 1 ∧
      MaxEntry (Soft k) ret ∧
      Module.finrank (★ ℂ) ((F (L+1)).map (ret * valve.map zComplex).mulVecLin) ≤ r
  lower :
    ∃ (pump : Matrix T (Unit ⊕ R) (★ ℤ)) (b : Matrix (Unit ⊕ R) Unit (★ ℂ)),
      valve * pump = matInl W E (★ ℤ) * p * matFst Unit R (★ ℤ) ∧
      matFst Unit R (★ ℂ) * b = 1 ∧
      MaxEntry (Cost k L) (pump.map zReal) ∧
      MaxEntry (Soft k) b ∧
      ∀ x, pump.map zComplex *ᵥ (b *ᵥ x) ∈ F (L+n)

end OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound
