module

public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.Local
public import OAI.NumberTheory.Langlands.ClosureHom.LocalLabel
public import OAI.NumberTheory.Langlands.FRep.Labels

/-!
# Local Hodge–Tate labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [PeriodRings] {p : ℕ} [Fact p.Prime]

/-- Hodge–Tate labels for a local geometric representation at a p-adic embedding.
Cyclotomic character has label +1. -/
def localHT (X : FRep (QpBar p) (AbsGal K)) (τ : PEmbedding p K) : Multiset ℤ :=
  X.htLabels (pGal K p τ.resChar_eq)
    ((pClosure K p τ.resChar_eq).labelEquiv (isometry_pClosure K p τ.resChar_eq) τ)

end OAI.NumberTheory.Langlands.FRep
