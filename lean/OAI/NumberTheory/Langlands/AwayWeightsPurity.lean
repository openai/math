module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Langlands.SubrepLattice
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.FRep.Recognized

/-!
# Weight theorem interface

Under arithmetic first-trace bounds, canonical purity at all big-good places.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

set_option autoImplicit false

namespace FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
  (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ)

def WeightAt (v : FinPlace F) (w : ℤ) : Prop :=
  ∀ x ∈ X.aFrobRoots v, HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2))

/-- Canonical nonnegative weight part: largest subrepresentation with this good weight. -/
def weightSub (w : ℕ) : X.Subrep :=
  sSup {S | (X.sub S).GoodWeight w}

abbrev weightBlock (w : ℕ) := X.sub (X.weightSub w)

/-- Weight assertions for one member satisfying the arithmetic bound. -/
structure Weighted : Prop where
  /-- The decomposition is characterized even at a single big-good place. -/
  characterize (v : FinPlace F) (hv : X.BigGood v) (w : ℕ) (S : X.Subrep) :
    (X.sub S).WeightAt v w ↔ S ≤ X.weightSub w
  pure (w : ℕ) (v : FinPlace F) (hv : X.BigGood v) :
    (X.weightBlock w).WeightAt v w
  weight (w : ℕ) : (X.weightBlock w).GoodWeight w
  vanishes (w : ℕ) : 2 * β < w → X.weightSub w = ⊥
  decompose (N : ℕ) (hN : 2 * β < N) :
    X.Iso (pi fun i : Fin N => X.weightBlock i)
  internal (N : ℕ) (hN : 2 * β < N) :
    Function.Bijective fun x : (i : Fin N) → X.weightBlock i => ∑ i, (x i).val
  roots (w : ℕ) (v : FinPlace F) (hv : X.BigGood v) :
    RootsOver ι E ((X.weightBlock w).aFrobRoots v)
  integral (w : ℕ) (v : FinPlace F) (hv : X.BigGood v) :
    ∀ x ∈ (X.weightBlock w).aFrobRoots v, IsIntegral ℤ x
  bound (w : ℕ) : (X.weightBlock w).IntegralBound ι E ((w : ℝ) / 2)
  finite : (Set.range (X.weightBlock 0).ρ).Finite
  coeff : X.BigGoodPrime p → X.weightSub 0 = ⊤
  real (hE : NumberField.IsTotallyReal E) (w : ℕ) :
    (X.weightBlock w).Iso ((X.weightBlock w).dual.tate w)
  simple {Y : FRep (QpBar p) (AbsGal F)} (hs : Y.Simple) (h : Y.IsSubquotient X) :
    ∃ w : ℕ, Y.GoodWeight w ∧ ∀ v : FinPlace F, X.BigGood v → Y.WeightAt v w
  generated {K : Type} [Field K] [NumberField K] (f : ClosureHom F K)
      {Y : FRep (QpBar p) (AbsGal K)} (hs : Y.Simple) (h : (X.galRes f).TensorGenerated Y) :
    ∃ w : ℤ, Y.GoodWeight w ∧ ∀ v : FinPlace K, (X.galRes f).BigGood v → Y.WeightAt v w

end FRep

namespace WeightMonodromy

class WeightTheorem : Prop where
  weighted {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
      (h : X.TraceOK) (b : X.ArithmeticBound ι E β) :
    X.Weighted ι E β
  blocks {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
      {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
      (h : X.TraceOK) (b : X.ArithmeticBound ι E β) (hy : Y.TraceOK)
      (r : X.SameTrace ι Y ι') (w : ℕ) :
    (X.weightBlock w).SameTrace ι (Y.weightBlock w) ι'

end WeightMonodromy

end OAI.NumberTheory.Langlands
