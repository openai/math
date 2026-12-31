module

public import OAI.NumberTheory.Langlands.FRep.Arithmetic
public import OAI.NumberTheory.Langlands.FRep.TensorMatch
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.CommonDefs

/-!
# APIs for exact comparison

Each class is a theorem we set out to prove. Splitting allows consumers to import
just what they need, e.g. WD comparison for two geometric semisimple representations
doesn't need the full arithmetic-implies-geometric theorem or even label recovery.

* `ArithmeticComparison`: tensor compatibility, after an arithmetic bound up to twist.
* `GeometricArithmetic`: geometric implies this arithmetic property.
* `ArithmeticCriterion`: equivalence.
* `AwayComparison`: exact compatibility away, with the arithmetic hypothesis.
* `ExactComparison`: exact compatibility, all places and across primes.
* `UniformModels`: a single field of definition.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable [LocalWDData]
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)

/-- `E` works for all local pairs as field of definition, even for tensor classes
(with Tate) over finite extensions. -/
def UniformWDField (E : IntermediateField ℚ (AlgClosure ℚ)) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
    ∀ {V}, (X.galRes f).withTate.TensorGenerated V →
      ∀ v, DefinedWD ι E (V.wd v)

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.WeightMonodromy

/-- Matching of tensor classes, under the arithmetic hypothesis. -/
class ArithmeticComparison : Prop where
  compare {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {p' : ℕ} [Fact p'.Prime]
      {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.TraceOK → Y.TraceOK → X.Arithmetic ι → X.SameTrace ι Y ι' →
      X.TensorMatch ι Y ι'
  withTate {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {p' : ℕ} [Fact p'.Prime]
      {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.TraceOK → Y.TraceOK → X.Arithmetic ι → X.SameTrace ι Y ι' →
      X.withTate.TensorMatch ι Y.withTate ι'

/-- Geometric implies arithmetic. -/
class GeometricArithmetic [PeriodRings] : Prop where
  arithmetic {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.Semisimple → ∀ ι, X.Arithmetic ι

/-- The arithmetic condition is equivalent to geometricity. -/
class ArithmeticCriterion [PeriodRings] : Prop extends GeometricArithmetic where
  geometric {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p} :
    X.TraceOK → X.Arithmetic ι → X.Geometric
  equiv {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} :
    X.TraceOK → ∀ ι, (X.Geometric ↔ X.Arithmetic ι)
  transfer {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {p' : ℕ} [Fact p'.Prime]
      {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.Geometric → X.Semisimple → Y.TraceOK → X.SameTrace ι Y ι' → Y.Geometric

/-- Away from the coefficient primes, exact compatibility across primes. -/
class AwayComparison [LocalWDData] : Prop where
  compare {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {p' : ℕ} [Fact p'.Prime]
      {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.TraceOK → Y.TraceOK → X.Arithmetic ι → X.SameTrace ι Y ι' →
      ∀ v : FinPlace F, v.p.val ≠ p → v.p.val ≠ p' → SameWD ι ι' (X.wd v) (Y.wd v)
  rational {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p} {E} :
    X.TraceOK → X.Arithmetic ι → X.TraceField ι E →
      ∀ v : FinPlace F, v.p.val ≠ p → RationalWD ι E (X.wd v)

/-- Exact compatibility across primes for geometric semisimple inputs. -/
class ExactComparison [PeriodRings] [LocalWDData] : Prop where
  compare {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {p' : ℕ} [Fact p'.Prime]
      {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.Geometric → X.Semisimple → Y.Geometric → Y.Semisimple → X.SameTrace ι Y ι' →
      ∀ v : FinPlace F, SameWD ι ι' (X.wd v) (Y.wd v)
  rational {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p} {E} :
    X.Geometric → X.Semisimple → X.TraceField ι E →
      ∀ v : FinPlace F, RationalWD ι E (X.wd v)

/-- One field of definition. -/
class UniformModels [PeriodRings] [LocalWDData] : Prop where
  field {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (ι : AlgClosure ℚ →+* QpBar p) :
    X.Geometric → X.Semisimple →
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧ X.UniformWDField ι E

end OAI.NumberTheory.Langlands.WeightMonodromy
