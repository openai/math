module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.Geo.SA.ComplexDefs
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModel

/-!
# Filtered log connection

Output interface for pure descent, dR part (Zilber–Pink §P variant). Compare `OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Coefficients.Coeff`
(moderate growth definition adapted from there).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG Geo

variable {s : PureDomain} {V : PeriodQuotient s}

/-- Polynomial growth in markings over semialgebraic points. -/
def SNCModel.Moderate (C : SNCModel V) (U : Set C.T) (e : s.D → Matrix s.n s.n ℂ) : Prop :=
  ∀ {Y : Type} [SACoord Y] [TopologicalSpace Y] [SASpace Set.univ Y]
    (k : Y → s.D), Continuous k → (∀ y, C.p (k y) ∈ U) →
    ∀ B : Y → ℝ, (∀ y, 2 ≤ B y) →
      (∀ f : C.T → ℂ, (∀ x ∈ U ∩ range C.u, MorphAt f x) →
        SA Set.univ (fun y => f (C.p (k y))) ∧ ∃ N : ℕ, ∀ y, ‖f (C.p (k y))‖ ≤ B y ^ N) →
      ∃ N : ℕ, ∀ y, ‖e (k y)‖ ≤ B y ^ N ∧ ‖(e (k y))⁻¹‖ ≤ B y ^ N

/-- Local frame of the extension, with connection and pairing. -/
structure Page (C : SNCModel V) [QForm C.T] where
  U : Set C.T
  zo : ZO U
  defined : Defined U
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  z : C.T → I → ℂ
  b : Finset I
  chart {x} : x ∈ U → C.Chart z b x
  qz {x} : x ∈ U → QMorphAt z x

  e : s.D → Matrix s.n s.n ℂ
  hol {d} : C.p d ∈ U → ∀ i j, HolAt (fun d => e d i j) d
  unit {d} : C.p d ∈ U → IsUnit (e d)
  eqvt {d} : C.p d ∈ U → ∀ g ∈ V.Γ, e (g • d) = s.r g * e d

  grade : s.n → ℤ
  flag {d} : C.p d ∈ U → s.F d = Spec.push (e d) (OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration grade)

  P : C.T → Matrix s.n s.n ℂ
  qP {x} : x ∈ U → ∀ i j, QMorphAt (fun x => P x i j) x
  nondeg {x} : x ∈ U → IsUnit (P x)
  pairing {d} : C.p d ∈ U → (e d)ᵀ * s.B.Q * e d = P (C.p d)

  A : I → C.T → Matrix s.n s.n ℂ
  qA {x} : x ∈ U → ∀ i j k, QMorphAt (fun x => A i x j k) x
  conn (c : ℂ → s.D) : HolAt c 0 → C.p (c 0) ∈ U →
    let x := C.p (c 0)
    HasDerivAt (fun t => e (c t)) (e (c 0) * ∑ i,
      (deriv (fun t => z (C.p (c t)) i) 0 / (if i ∈ b then z x i else 1)) • A i x) 0
  griff {x} : x ∈ U → ∀ i j k, grade j < grade k - 1 → A i x j k = 0
  nil {x} : x ∈ U → ∀ v : I → ℂ, (∀ i, v i ≠ 0 → i ∈ b ∧ z x i = 0) →
    IsNilpotent (∑ i, v i • A i x)

  moderate : C.Moderate U e

attribute [instance] Page.fin Page.dec

/-- Algebraic compatibility. -/
def Page.Compatible {C : SNCModel V} [QForm C.T] (s₁ s₂ : Page C) : Prop :=
  ∃ f : C.T → Matrix s.n s.n ℂ,
    (∀ x ∈ s₁.U ∩ s₂.U, IsUnit (f x) ∧ ∀ i j, QMorphAt (fun x => f x i j) x) ∧
    ∀ d, C.p d ∈ s₁.U ∩ s₂.U → s₁.e d * f (C.p d) = s₂.e d

/-- Compactification with local frames as above. -/
structure Atlas (V : PeriodQuotient s) [QForm V.X] where
  C : SNCModel V
  [q : QForm C.T]
  rational : C.Rational
  page : C.T → Page C
  through (x) : x ∈ (page x).U
  zeros (x) : ∀ i ∈ (page x).b, (page x).z x i = 0
  compat (x y) : (page x).Compatible (page y)

attribute [instance] Atlas.q

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
