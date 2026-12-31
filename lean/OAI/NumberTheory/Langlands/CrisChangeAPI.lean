module

public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.Local

/-!
# WD transport of a potential period isomorphism

Uses the same neighborhood of identity on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open Module Topology

variable [PeriodRings] [LocalWDData]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

def LocalWD.IsomorphicOn (D D' : WD (QpBar p) (LocalWeil K)) (H : Set (AbsGal K)) : Prop :=
  ∃ e : D ≃ₗ[QpBar p] D',
    (∀ v, e (D.N v) = D'.N (e v)) ∧
    ∀ w, LocalWeil.toGalois K w ∈ H → ∀ v, e (D.r.ρ w v) = D'.r.ρ w (e v)

local notation "k" => QpBar p

structure LocalWDChangeAt (X Y : FRep k (AbsGal K)) : Prop where
  of_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Set (AbsGal K)} (hH : H ∈ 𝓝 1)
    (b : Basis ι k X) (c : Basis ι k Y)
    (U : Matrix ι ι k) (hu : IsUnit U)
    (hg : ∀ g ∈ H,
      LinearMap.toMatrix c c (Y.ρ g) * U = U * LinearMap.toMatrix b b (X.ρ g)) :
    LocalWD.IsomorphicOn X.localWD Y.localWD H
  of_cris (j : ClosureHom ℚ_[p] K) (hj : Isometry j.base)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Set (AbsGal K)} (hH : H ∈ 𝓝 1)
    (b : Basis ι k X) (c : Basis ι k Y)
    (U : Matrix ι ι (BCris p)) (hu : IsUnit U) (hφ : U.map (BCris.phi p) = U)
    (hg : ∀ g ∈ H, ∃ A B : Matrix ι ι ℚ_[p],
      LinearMap.toMatrix b b (X.ρ g) = A.map (algebraMap _ k) ∧
      LinearMap.toMatrix c c (Y.ρ g) = B.map (algebraMap _ k) ∧
      B.map (algebraMap _ (BCris p)) * U.map (j.galMap g • ·) =
        U * A.map (algebraMap _ (BCris p))) :
    LocalWD.IsomorphicOn X.localWD Y.localWD H

class LocalWDChangeAPI : Prop where
  localWDChange {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] {X Y : FRep (QpBar p) (AbsGal K)}
    (hX : X.LocalGeometric) (hY : Y.LocalGeometric) : LocalWDChangeAt X Y

namespace FRep.LocalGeometric
export LocalWDChangeAPI (localWDChange)
end FRep.LocalGeometric
end OAI.NumberTheory.Langlands
