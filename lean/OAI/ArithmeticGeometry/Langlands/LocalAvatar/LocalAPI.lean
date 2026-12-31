module

public import OAI.NumberTheory.Langlands.FRep.LocalHT
public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.LocalWeil.Class

/-!
# Rank-one local comparison

Arithmetic convention throughout. API; to be proved using Lubin periods and
Lang, plus admissibility/WD theories and CFT.
-/

public section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands
open Topology

/-- Local avatar theorem (API). Works at any residue characteristic;
the label set is empty away from p. -/
class LocalAvatar [PeriodRings] [LocalWDData] : Prop where
  of_eventually {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)}
      (hX : X.dim = 1) (hc : X.IsContinuous) (h : PEmbedding p K → ℤ)
      (hh : ∀ᶠ g in 𝓝 1, X.char (LocalWeil.toGalois K g) *
        (∏ᶠ τ : PEmbedding p K, (τ.1 (LocalWeil.classArith K g)) ^ h τ) = 1) :
      X.LocalGeometric ∧ ∀ τ, X.localHT τ = {h τ}
  formula {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)}
      (hX : X.dim = 1) (hg : X.LocalGeometric) (h : PEmbedding p K → ℤ)
      (hh : ∀ τ, X.localHT τ = {h τ}) (g : LocalWeil K) :
      X.localWD.r.char g = X.char (LocalWeil.toGalois K g) *
        ∏ᶠ τ : PEmbedding p K, (τ.1 (LocalWeil.classArith K g)) ^ h τ

end OAI.ArithmeticGeometry.Langlands
