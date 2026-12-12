module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MatchedFactors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MobiusBoundary
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SymmetricPower
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Dual
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Existence

/-!
# Coefficients and lattices for three tensor factors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Tangent Coefficients LogLattice

variable {S : Hall}
  {k n : Type} [DecidableEq k] [Fintype k] [DecidableEq n] [Fintype n]
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι}

variable {U : Hall}

abbrev TensorIndex (n : Type) (r : ℕ) :=
  n × (Fin (r+1) × Fin (r+1))

def auxiliaryTensor (B : Bool → Coeff U (Fin 2)) (r : ℕ) :=
  ((B false).sym r).tensor ((B true).sym r).dual

def warp (L : Coeff U n) (B : Bool → Coeff U (Fin 2)) (r : ℕ) :
    Coeff U (TensorIndex n r) := L.tensor (auxiliaryTensor B r)

variable [Current] (V : Panel 2 S k) (D : MobiusBoundary P)
  (L : Coeff D.out.total.H n)
  (B : Bool → Coeff D.out.total.H (Fin 2))

structure TensorFactors : Prop where
  mon : D.full.poly.Monic
  sep : D.out.poly.Separable
  inhabited : Nonempty n
  good : L.Good
  goodB (i) : (B i).Good
  wt : L.w = 0
  wtB (i) : (B i).w = 1
  gradeB (i) : (B i).grade = ![1,0]
  span (r) : FullVerticalSpan D.out.base (warp L B r).toArithmeticSystem
  relay (g : P.A) (hg : g ≠ 0) :
    ∃ d : S.A, d ≠ 0 ∧
    ∀ (S' : Hall) (f : Pass S' S), IsUnit (f.ψ d) →
    ∃ j : Hom S' P.H, IsUnit (j.ψ g) ∧
      Nonempty (Link D.edge L j (V.pull f)) ∧
      Nonempty (MatchedFactors D.edge (B false) (B true) j)

def size : Fin 2 → ℤ := ![2,-2]

structure TensorFactorTest : Prop extends TensorFactors V D L B where
  test (p) : Test D.out L D.full.poly 0 p
  testB (i p) : Test D.out (B i) 1 size p

structure LatticeFactors (K : SplitBundle P.A ι n) (R : Bool → SplitBundle P.A ι (Fin 2)) : Prop
    extends TensorFactors V D L B where
  done_ : Done D.out L D.full.poly K
  doneB (i) : Done D.out (B i) 1 (R i)
  δ (i) : (R i).δ = size
  basis (i) : (R i).S = 1
  basis' (i) : (R i).T = 1
