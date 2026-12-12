module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.NearbyMarking

/-!
# Boundary data for a seed

An `BoundaryVariation b V` packages the nilpotent logarithm, limit MHS,
and boundary panel of a PeriodVariation V in a neighboring-marking setup b.
The sign convention of N corresponds to positive translation
of τ acting on the *left* of P:
`P(τ+1) = exp N P(τ)`. Thus positive monodromy along that
loop acts by exp(-N).
The limit comparison is defined by the constant term of
exp(-τN)P(τ).
Credits as throughout (see PeriodVariation).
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

open scoped Real

variable {n : Type} [DecidableEq n] [Fintype n]

variable (b : NearbyMark B)

lemma NearbyMark.add_turn (y τ) (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) (k : ℤ) :
    ‖Puiseux.q (τ + k)‖ ≤ 2 * b.rad y := by
  rwa [Puiseux.q_add, Tangent.q_int, mul_one]

lemma NearbyMark.turn_loc (y τ) (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) (k : ℤ) :
    B.U.loc (b.seat y τ) = B.U.loc (b.seat y (τ+k)) := by
  apply B.open.injective_coord
  rw [b.coord _ _ h, b.coord _ _ (b.add_turn y τ h k),
    Puiseux.q_add, Tangent.q_int, mul_one]

def turn (V : ArithmeticSystem 2 B.U n) : GL n ℚ :=
  V.shift _ _ (b.turn_loc _ _ (b.bound_home B.D.zero) 1)

variable [Tangent.Current]

structure BoundaryVariation (V : PeriodVariation B n) where
  N : Matrix n n ℚ
  nil : IsNilpotent N
  exp : NormedSpace.exp (N.map (algebraMap ℚ ℂ)) =
    (turn b V.toArithmeticSystem).val.map (algebraMap ℚ ℂ)
  fiber : B.D.Mark → Groups.MHS n
  P : B.D.Mark → GL n ℂ
  untwist : B.D.Mark → ℂ → GL n ℂ
  raw (y τ) (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) :
    (V.P (b.seat y τ)).val =
      NormedSpace.exp (τ • N.map (algebraMap ℚ ℂ)) *
      (untwist y (Puiseux.q τ)).val
  zero (y) : untwist y 0 = P y
  cont : Continuous P
  analytic (y z) (h : ‖z‖ < 2 * b.rad y) :
    AnalyticAt ℂ (fun t => (untwist y t).val) z
  W (y m) : (fiber y).W m =
    OAI.NumberTheory.Transcendence.MumfordTate.Spec.mw (N.map (algebraMap ℚ ℂ)) (m - V.w)
  F (y) : (fiber y).F =
    FlagInterpolation.push (P y).val (V.Fd (B.base.pt (B.D.loc y)))
  lowers (y) : OAI.NumberTheory.Transcendence.MumfordTate.Spec.Lowers (N.map (algebraMap ℚ ℂ)) (fiber y).F
  residue (y) :
    (2 * π * Complex.I : ℂ) • ((P y).val * V.res (B.D.loc y)) =
      N.map (algebraMap ℚ ℂ) * (P y).val
  fits (g : Plot B.D) :
    HasDerivAt (fun z => (P (g.pt z)).val)
      ((P (g.pt 0)).val * V.boundaryEval g) 0
  P_eq (s t e) :
    P t = GeneralLinearGroup.map (algebraMap ℚ ℂ)
      ((b.funnel.pull V.toArithmeticSystem).shift s t e) * P s
  morph (s t e) : (fiber s).IsHom (fiber t)
    (((b.funnel.pull V.toArithmeticSystem).shift s t e).val.map (algebraMap ℚ ℂ))

variable {b}

namespace BoundaryVariation

variable {V : PeriodVariation B n} (c : BoundaryVariation b V)

/-- Complex matrix of the nilpotent. -/
def nc := c.N.map (algebraMap ℚ ℂ)

/-- Boundary panel. -/
def panel : Panel 2 B.D n where
  toArithmeticSystem := b.funnel.pull V.toArithmeticSystem
  fiber := c.fiber
  weight s t := funext fun _ => (c.W s _).trans (c.W t _).symm
  morph := c.morph
  P := c.P
  P_eq := c.P_eq

end BoundaryVariation

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
