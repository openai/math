module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.TraceSpectra

/-!
# Recognition at all good places

"Good" here is P7 constituents' local convention. In particular the
coefficient prime may be good.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
  (Y : FRep (QpBar p') (AbsGal F)) (ι' : AlgClosure ℚ →+* QpBar p')
variable (E : IntermediateField ℚ (AlgClosure ℚ))

/-- Good rational prime in the sense of P7 constituents. -/
def BigGoodPrime (q : ℕ) : Prop :=
  ∀ v : FinPlace F, v.p.val = q → v.absRamIdx = 1 ∧ X.UnramifiedAt v

def BigGood (v : FinPlace F) : Prop := X.BigGoodPrime v.p.val

/-- Arithmetic conclusions of P7 recognition for a single representation. -/
structure Recognized (β : ℝ) : Prop where
  finite : FiniteDimensional ℚ E
  nonneg : 0 ≤ β
  jordan : ∀ v, X.BigGood v → JordanOver ι E (X.ρ v.aFrob)
  integral : ∀ v, X.BigGood v → ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x
  bound : ∀ v, X.BigGood v → ∀ x ∈ X.aFrobRoots v, AllNormLe x ((v.q : ℝ) ^ β)

/-- Agreement at jointly good places, as in recognition for a pair. -/
structure RecognizedPair : Prop where
  dim : X.dim = Y.dim
  jordan : ∀ v, X.BigGood v → Y.BigGood v →
    SameJordan ι ι' (X.ρ v.aFrob) (Y.ρ v.aFrob)

end OAI.NumberTheory.Langlands.FRep
