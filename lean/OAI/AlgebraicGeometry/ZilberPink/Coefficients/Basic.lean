module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.Geo.SA.ComplexDefs

/-!
# A coefficient palette

For our variant on Zilber–Pink §G; see CurveDetection and LineCohomology plans. Pure VHS with
algebraic flat structure and filtration, real polarization, lattices,
arithmetic transport. Uses/adapts throughout, especially
`PeriodBounds.MarkedSystems` (`Panel`, `HodgeSystem`, `Fits`, Polarizations `Polar`) and
Conventions for iterated periods (flags, `Antipodal`, frames).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Geo
open scoped KaehlerDifferential

/-- Budget for polynomial growth, parameterized. -/
structure Growth (X : Type*) where
  base : X → ℝ
  two (x : X) : 2 ≤ base x

namespace Growth

variable {X : Type*} (g : Growth X)

/-- Polynomial bound. -/
def Bound {E : Type*} [Norm E] (f : X → E) : Prop :=
  ∃ k : ℕ, ∀ x, ‖f x‖ ≤ g.base x ^ k

def marks {H : Hall} (x : X → H.Mark) : Prop := ∀ a : H.A, g.Bound (fun t ↦ H.eval (x t) a)

/-- Entrywise bound. -/
def Mat {m n : Type*} (M : X → Matrix m n ℂ) : Prop := ∀ i j, g.Bound (fun t ↦ M t i j)

/-- Bounds both ways. -/
def Pair {n : Type*} [DecidableEq n] [Fintype n] (M : X → GL n ℂ) : Prop :=
  g.Mat (fun t ↦ (M t).val) ∧ g.Mat (fun t ↦ ((M t)⁻¹).val)

end Growth

variable {H : Hall}

def SemialgebraicMark {X : Type} [SACoord X] (x : X → H.Mark) : Prop :=
  ∀ a : H.A, SA Set.univ (fun t ↦ H.eval (x t) a)

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Both P and its inverse have polynomial growth along any continuous
marking with semialgebraic underlying map. -/
def Moderate (P : H.Mark → GL n ℂ) : Prop :=
  ∀ {X : Type} [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]
    (x : X → H.Mark), Continuous x → SemialgebraicMark x →
    ∀ g : Growth X, g.marks x → g.Pair (P ∘ x)

/-- Raw coefficient data (for semantic conditions see `Good`):
arithmetic Betti system; weight; de Rham grading for F; comparison
**from** de Rham **to** Betti; Betti pairing; de Rham pairing
matching B up to scale c; connection forms. -/
structure Coeff (H : Hall) (n : Type) [DecidableEq n] [Fintype n] extends ArithmeticSystem 2 H n where
  w : ℤ
  grade : n → ℤ
  P : H.Mark → GL n ℂ
  B : Pairing n
  J : GL n H.A
  c : ℂˣ
  omega : Matrix n n Ω[H.A⁄ℚ]

namespace Coeff

variable (V : Coeff H n)

def flag (s : H.Mark) : Filtration n :=
  push (V.P s).val (OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration V.grade)

open GeneralLinearGroup in
/-- Pure, polarized, integral, flat and moderate. -/
structure Good : Prop where
  P_eq (s t : H.Mark) (e : H.loc s = H.loc t) :
    V.P t = GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.shift s t e) * V.P s
  anti (s) : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal V.B V.w (V.flag s)
  /-- Signed symmetry, equivalently `i^w B.Q` real. -/
  sign : V.B.Qᵀ = ((-1 : ℂ)^V.w) • V.B.Q
  pol (s) :
    (V.P s).valᵀ * V.B.Q * (V.P s).val = V.c.val • V.J.val.map (H.eval s)
  integral : V.Integral
  bettiIntegral : V.BettiIntegral
  fits (g : Plot H) (i j : n) :
    HasDerivAt (fun z ↦ (V.P (g.pt z)).val i j)
      (((V.P (g.pt 0)).val * V.omega.map g.hit) i j) 0
  griff (i j : n) : V.grade i < V.grade j - 1 → V.omega i j = 0
  moderate : Moderate V.P

end Coeff
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
