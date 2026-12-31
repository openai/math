module

public import OAI.NumberTheory.Langlands.LocalWDAPI

/-! Coinvariants of WD realization away from p. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open LocalWeil

class LocalWDCoinvAPI [LocalWDData] : Prop where
  exists_surjective_localWD_coinv {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.IsContinuous) (hp : (resChar K).val ≠ p) :
    ∃ π : X →ₗ[QpBar p] X.localWD.coinv, Function.Surjective π ∧
      (∀ w x, π (X.ρ (toGalois K w) x) = X.localWD.coinv.ρ w (π x)) ∧
      ∃ H₀ : OpenSubgroup (AbsGal K), ∀ H : OpenSubgroup (AbsGal K), H ≤ H₀ →
        LinearMap.ker π = Submodule.span (QpBar p) {y | ∃ g ∈ H, g ∈ AbsGal.inertia K ∧
          ∃ x, y = X.ρ g x - x}

namespace FRep.IsContinuous

export LocalWDCoinvAPI (exists_surjective_localWD_coinv)

end FRep.IsContinuous
end OAI.NumberTheory.Langlands
