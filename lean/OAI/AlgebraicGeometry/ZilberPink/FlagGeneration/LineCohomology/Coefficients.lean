module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CurveFamily
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Coefficients

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Input data for LineCohomology

As CurveDetection and LineCohomology plans; includes the universal Betti extension
constructed topologically (separately).
-/

open Matrix Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}

variable {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

open Geometry

/-- Coefficients on fixed geometry. X labels the Betti output. L is the
universal extension on the punctured family. -/
structure Line (G : Geometry B) (n : Type) [DecidableEq n] [Fintype n] where
  V : Coefficients.Coeff G.H n
  K : LogLattice.SplitBundle B.A (Option ι) n
  X : ArithmeticSystem 2 B.U (G.Index n)
  L : ArithmeticSystem 2 G.U (n ⊕ G.Index n)

namespace Line
variable (T : Line G n)

/-- Coefficients in split basis; in particular `T.split.P` computes periods
in the basis actually used by LineCohomology. -/
def split := T.K.split G.toStrip T.V

/-- SplitBundle after specializing. -/
def rack (p : B.H.Pt) := T.K.map p.toRingHom

/-- Relative connection numerator. -/
def num (p : B.H.Pt) := (T.rack p).num none

/-- At the double puncture, residue after dividing the frame by z. -/
def A (p : B.H.Pt) : Matrix n n ℂ :=
  ((G.eval p).coeff 2)⁻¹ • (T.num p).map (·.coeff 1) - 1

structure Good (M : G.Choice) : Prop where
  coeff : T.V.Good
  adapted : T.K.Adapted T.V.grade
  fits : T.K.Match G.toStrip T.V G.poly
  deg : T.K.NumDeg G.poly (G.d+1) (algebraMap ℚ B.A 2⁻¹)
  pol : T.K.QDeg (G.d+2)
  simple (p c) : (G.eval p).eval c = 0 → ¬ Special p c →
    ∀ z ∈ spectrum ℂ
      (((derivative (G.eval p)).eval c)⁻¹ • (T.num p).map (·.eval c)),
      z.im = 0 ∧ 0 < z.re ∧ z.re < 1
  double (p) : Edge p → (T.num p).map (·.coeff 0) = 0 ∧ IsNilpotent (T.A p)
  lift (a i j) :
    G.poly ∣ C (fac B a) * T.K.num (some a) i j + G.k a * T.K.num none i j
  static (p q) : G.Scales p q →
    (T.num p = T.num q ∧ (T.rack p).S = (T.rack q).S)
  speed (p) : Edge p → (T.rack p).num (some (some G.u)) = 0
  integral : T.X.Integral
  bettiIntegral : T.X.BettiIntegral
  block (s t h) : ∃ c, (T.L.shift s t h).val = Matrix.fromBlocks
    ((T.V.toArithmeticSystem.pull M.lift).shift s t h).val c 0
    ((T.X.pull M.openBase).shift s t h).val
  detects (b : B.U.Mark) (v : (n ⊕ G.Index n) → ℂ) :
    (∀ s ∈ M.Fiber b, ∀ t ∈ M.Fiber b, ∀ h,
      ((T.L.shift s t h).val.map (algebraMap ℚ ℂ)) *ᵥ v = v) → v = 0
