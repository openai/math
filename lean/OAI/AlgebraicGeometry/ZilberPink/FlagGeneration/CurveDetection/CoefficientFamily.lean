module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitQuotients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MobiusBoundary
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientLattice
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Existence

/-!
# Families of coefficient systems on punctured lines

Intermediate result after fixing the punctured lines and coefficient
sequences on them, before the last signs and moving punctures.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Tangent
open Groups (FI)

variable [Current] {S : Hall} {k : Type} [DecidableEq k] [Fintype k]
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι}

structure CoefficientData (V : Panel 2 S k) (D : MobiusBoundary P) (n : ℕ → FI)
    (T : ∀ m, CoefficientLattice D.out (n m)) : Prop where
  monic : D.full.poly.Monic
  sep : D.out.poly.Separable
  big (m) : 2 ≤ Fintype.card (n m)
  good (m) : (T m).V.Good
  wt (m) : (T m).V.w = 0
  done_ (m) : LogLattice.Done D.out (T m).V D.full.poly (T m).K
  shines (m) : FullVerticalSpan D.out.base (T m).V.toArithmeticSystem
  worth (m) : ∃ h, (T m).ExtremeForm h ∧ ∀ s, (V.fiber s).F (h + m) = ⊤
  afloat : FamilyBounds n T
  relay (r : P.A) (hr : r ≠ 0) :
    ∃ d : S.A, d ≠ 0 ∧ ∀ (S' : Hall) (f : Pass S' S), IsUnit (f.ψ d) →
      ∃ j : Hom S' P.H, IsUnit (j.ψ r) ∧
        LimitQuotients D.edge n (fun m => (T m).V) j (V.pull f)

def CoefficientFamily (V : Panel 2 S k) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : Plain S.E ι)
    (D : MobiusBoundary P) (n : ℕ → FI) (T : ∀ m, CoefficientLattice D.out (n m)),
    CoefficientData V D n T
