module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.PolarizedVariation

/-!
# Seed variations

In *Effective Zilber–Pink* we need estimates as geometry and
depth vary, along arithmetic arcs. We study variations on
a fixed geometric open U, with a boundary D in a smooth total space.
Toward the needed uniformity, we also fix:
* a comparison matrix over U;
* value of the polarization in the de Rham trivialization;
* a holomorphic (actually algebraic) extension of the de Rham
  filtration;
* the coefficients of the connection, logarithmically extended
  with nilpotent residue.

This adopts the conventions of the Zilber–Pink manuscript and OpenAI's work on periods extensively.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}

open KaehlerDifferential

/-- Ambient coordinates of the marked boundary point. -/
def center (B : BoundaryPair E ι) (y : B.D.Mark) : ι → ℂ :=
  B.face.coord (B.D.loc y)

structure PeriodVariation (B : BoundaryPair E ι) (n : Type) [DecidableEq n] [Fintype n]
    extends ArithmeticSystem 2 B.U n where
  P : B.U.Mark → GL n ℂ
  Fd : B.H.Pt → FlagInterpolation.Tape ℂ n
  w : ℤ
  pairing : OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing n
  J : Matrix n n B.A
  ω : Option ι → Matrix n n B.A

variable {n : Type} [DecidableEq n] [Fintype n]

namespace PeriodVariation

variable (V : PeriodVariation B n)

/-- Fiber Hodge flag. -/
def F (x : B.U.Mark) : FlagInterpolation.Tape ℂ n :=
  FlagInterpolation.push (V.P x).val (V.Fd (B.loc.pt (B.U.loc x)))

/-- Nilpotent residue of the connection. -/
def res (y : B.D.Pt) : Matrix n n ℂ :=
  (V.ω none).map (B.base.pt y)

def Adapts (g : Matrix n n B.A) (e : n → ℤ) : Prop :=
  ∀ (x : B.H.Pt), IsUnit (g.map x) →
    V.Fd x = FlagInterpolation.push (g.map x) (FlagInterpolation.std e)

def smoothEval (g : Plot B.U) : Matrix n n ℂ :=
  ∑ i : Option ι, (g.hit (D ℚ B.U.A (B.open.X i)) /
    i.elim (B.U.eval (g.pt 0) (B.open.X none)) (fun _ => 1)) •
    (V.ω i).map (B.loc.pt (B.U.loc (g.pt 0)))

def boundaryEval (g : Plot B.D) : Matrix n n ℂ :=
  ∑ i, g.hit (D ℚ B.D.A (B.face.X i)) •
    (V.ω (some i)).map (B.base.pt (B.D.loc (g.pt 0)))

structure Good : Prop where
  integral : V.Integral
  bettiIntegral : V.BettiIntegral
  anti (x) : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal V.pairing V.w (V.F x)
  sign : V.pairing.Qᵀ = ((-1 : ℂ)^V.w) • V.pairing.Q
  P_eq (x y e) :
    V.P y = GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.shift x y e) * V.P x
  pol : ∃ c : ℂˣ, ∀ x, (V.P x).valᵀ * V.pairing.Q * (V.P x).val =
    c.val • V.J.map (B.loc.pt (B.U.loc x))
  cont : Continuous V.P
  fits (g : Plot B.U) :
    HasDerivAt (fun z => (V.P (g.pt z)).val)
      ((V.P (g.pt 0)).val * V.smoothEval g) 0
  nil (y) : IsNilpotent (V.res y)
  cover (x : B.H.Pt) : ∃ g e, V.Adapts g e ∧ IsUnit (g.map x)
  griff (g : Plot B.U) : OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (V.F ∘ g.pt) 0

end PeriodVariation
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
