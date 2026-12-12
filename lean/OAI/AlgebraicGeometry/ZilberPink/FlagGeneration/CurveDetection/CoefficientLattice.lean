module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ArithmeticExtension
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Coefficients
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UniformSeeds

/-!
# Coefficient systems with bounded lattices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups (FI)
open Polynomial GrowthBounds Coefficients LogLattice HodgeMetric

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι}

structure CoefficientLattice (s : P.Strip) (n : Type) [DecidableEq n] [Fintype n] where
  V : Coeff s.total.H n
  K : SplitBundle P.A ι n

namespace CoefficientLattice
variable {s : P.Strip}

/-- A full-width weight-zero form: a regular top step.
Prepared on the finite plane. -/
def ExtremeForm {n : Type} [DecidableEq n] [Fintype n] (T : CoefficientLattice s n) (h : ℤ) : Prop :=
  (∀ i, h ≤ T.V.grade i ∧ T.V.grade i ≤ -h) ∧
  ∀ p : P.H.Pt, ∃ a : n → ℂ[X], a ≠ 0 ∧
    (∀ i, Deg (a i) (T.K.δ i)) ∧
      ∀ i, T.V.grade i < -h → ((T.K.map p.toRingHom).S.val *ᵥ a) i = 0

end CoefficientLattice

variable {H : Hall} (n : ℕ → FI)

structure CoefficientBounds (V : ∀ m, Coeff H (n m)) : Prop where
  card : BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ (Fintype.card (n m)) t
  grade : BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ ((V m).w, (V m).grade) t
  tariff : Tariff n (fun m => (V m).toArithmeticSystem)
  upper (p : Placement H) (g : Growth p.X) :
    g.marks p.f → BoundExists fun t => ∀ m x,
      WithinBound ⟨m,g.base x,g.two x⟩ ((V m).P (p.f x)) t

def LatticeBounds (K : ∀ m, SplitBundle P.A ι (n m)) : Prop :=
  BoundExists fun t => ∀ m,
    WithinBound ⟨m,.two⟩ ((K m).δ, (K m).S, (K m).T, (K m).num, (K m).Q) t

def FamilyBounds {s : P.Strip} (T : ∀ m, CoefficientLattice s (n m)) : Prop :=
  CoefficientBounds n (fun m => (T m).V) ∧ LatticeBounds n (fun m => (T m).K)
