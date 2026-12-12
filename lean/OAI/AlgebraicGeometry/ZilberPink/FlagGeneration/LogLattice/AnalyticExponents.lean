module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Frobenius
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Saturation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AdaptedBases

/-!
# Intermediate stage: analytic exponent witnesses and saturation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

variable {s : P.Strip}

structure Stage (V : Coeff s.total.H n) (h : P.A[X]) (δ : n → ℤ) where
  sound : V.Sound
  p : P.H.Pt
  line : Line p.toRingHom s.poly
  mon : h.Monic
  dvd : h ∣ s.poly
  ordinary : Ordinary p V δ
  exponent : ℂ → Matrix n n ℂ
  localGauge : ℂ → ℂ → Matrix n n ℂ
  value : ℂ → Matrix n n ℂ
  range (c) (hc : ev p.toRingHom c s.poly = 0) :
    RangeSpec (exponent c) (ev p.toRingHom c h)
  frob (c) (hc : ev p.toRingHom c s.poly = 0) :
    Frobenius p V c (exponent c) (localGauge c)
  reg (c) (hc : ev p.toRingHom c s.poly = 0) : Reg (localGauge c) (value c)
  sat : Sat p.toRingHom s.poly value

def Ready (V : Coeff s.total.H n) (h : P.A[X]) (δ : n → ℤ)
    (S T : GL n P.A[X]) : Prop :=
  MatchGrades V.grade δ S T ∧
  Nonempty (Stage (V.basisChange (GeneralLinearGroup.map s.ringMap S)) h δ)

def Prepared (s t : P.Strip) (V : Coeff s.total.H n) : Prop :=
  ∃ (d : s.total.Shrinks t.total) (B : GL n t.total.A) (δ : n → ℤ)
    (S T : GL n P.A[X]),
    ShiftGE V.grade V.grade 0 B.val ∧
    Ready (V.basisChange (GeneralLinearGroup.map d.incl.ψ B)) t.poly δ S T
