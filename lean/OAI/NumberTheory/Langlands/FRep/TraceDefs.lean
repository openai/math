module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.DegreeOne
public import OAI.NumberTheory.Langlands.WDSize

/-!
# First-trace hypotheses (arithmetic Frobenius)

Shared across recognition, weights, compatibility etc. of P7 and further papers.
A trace is matched "almost everywhere" at **absolute degree-one** places.
No density interpretation here: only finitely many exceptions are allowed.
The sparse-sampling hypotheses are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
  (Y : FRep (QpBar p') (AbsGal F)) (ι' : AlgClosure ℚ →+* QpBar p')
variable (E : IntermediateField ℚ (AlgClosure ℚ))

/-- Category hypotheses on representations tested by their traces.
Not necessarily geometric. -/
structure TraceOK : Prop where
  isContinuous : X.IsContinuous
  finitelyRamified : X.FinitelyRamified
  semisimple : X.Semisimple

/-- Algebraicity and agreement of degree-one first traces, apart from finitely many exceptions. -/
def SameTrace : Prop :=
  ∀ᶠ v in degreeOne F, ∃ t, X.aFrobTrace v = ι t ∧ Y.aFrobTrace v = ι' t

/-- A field containing almost all the degree-one first traces. -/
def TraceField : Prop :=
  ∀ᶠ v in degreeOne F, ∃ t ∈ E, X.aFrobTrace v = ι t

/-- Arithmetic first-trace bound of P7, `eq:tr-arithmetic`, with exponent `β`. -/
structure ArithmeticBound (β : ℝ) : Prop where
  finite : FiniteDimensional ℚ E
  nonneg : 0 ≤ β
  bound : ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in degreeOne F,
    ∃ t ∈ E, X.aFrobTrace v = ι t ∧ IsIntegral ℤ (m * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)

/-- Arithmetic first-trace bound with no denominator. -/
structure IntegralBound (β : ℝ) : Prop where
  finite : FiniteDimensional ℚ E
  nonneg : 0 ≤ β
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in degreeOne F,
    ∃ t ∈ E, X.aFrobTrace v = ι t ∧ IsIntegral ℤ t ∧ AllNormLe t (C * (v.q : ℝ) ^ β)

/-- Pure of a given weight at all but finitely many places. -/
def GoodWeight (w : ℤ) : Prop :=
  ∀ᶠ v : FinPlace F in cofinite, ∀ x ∈ X.aFrobRoots v,
    HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2))

end OAI.NumberTheory.Langlands.FRep
