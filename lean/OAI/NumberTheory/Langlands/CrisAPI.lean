module

public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.FRep.DCrisFixedEquiv.DCrisPhi
public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import OAI.NumberTheory.Langlands.WD.Fss

/-!
# WD realization over p and crystalline periods (interface)

We use a choice `j` of realization on algebraic closures. In particular, one can use
`pClosure` whenever the residue characteristic is p; and for the field of p-adics one
can use the identity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open WeilDegree Module
open scoped TensorProduct

variable [PeriodRings] [LocalWDData]
variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime]
variable (X : FRep (QpBar p) (AbsGal K)) (j : ClosureHom ℚ_[p] K)

local notation "k" => QpBar p
local notation "A" => (k ⊗[ℚ_[p]] BCris p)
local notation "r" => X.localWD.eulerPart
local notation "w" => frob (LocalWeil K)
local notation "i" => j.galMap.toMonoidHom

structure LocalWDCrisAt [PeriodRingFacts] : Prop where
  fixed : Nonempty
    (X.DCrisFixed i ≃ₗ[k] LinearMap.ker ((r).ρ w - LinearMap.id))
  semisimple : X.localWD.Fss → Module.End.IsSemisimple (X.DCrisPhi i)
  unramified : X.localWD.Unramified ↔ X.CrisAdmissible i
  of_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k X) (Y : Matrix ι ι A) (hu : IsUnit Y)
    (hy : ∀ g, (LinearMap.toMatrix b b (X.ρ g)).map (algebraMap k A) *
      Y.map ((BCris.rep i g).baseChange k) = Y)
    (M : Matrix ι ι k)
    (hm : Y.map (((BCris.phi p) ^ absResDegree K).toLinearMap.baseChange k) *
      M.map (algebraMap k A) = Y) :
    X.localWD.Unramified ∧ ∃ d : Basis ι k X.localWD,
      LinearMap.toMatrix d d (X.localWD.r.ρ w) = M

class LocalWDCrisAPI [PeriodRingFacts] : Prop where
  localWDCris {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric)
    (j : ClosureHom ℚ_[p] K) (hj : Isometry j.base) : LocalWDCrisAt K p X j

namespace FRep.LocalGeometric
export LocalWDCrisAPI (localWDCris)
end FRep.LocalGeometric
end OAI.NumberTheory.Langlands
