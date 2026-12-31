module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.Blocks.ParInd

/-!
# Induction in stages

Interface including the singleton case (no induction), the general
stages formula for tensor products, order-preserving reindexing,
and a specialization to principal series. In the latter we include
the compatibility needed to infer support of sections in the nested model.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

noncomputable section

open Arch

variable {K}

/-- Representation of block Levi by principal series on each factor. -/
abbrev leviPrincipal (χ : Fin n → LocalChar K) :
    HilbRep (∀ i, MGL (s.size i) K) :=
  HilbRep.tensor (fun i => principal (χ ∘ s.coord i))

/-- Induction in stages for principal series with support compatibility. -/
def PrincipalStages (χ : Fin n → LocalChar K) : Prop :=
  let τ := s.leviPrincipal χ
  ∃ e : principal χ ≃ₗᵢ[ℂ] s.lowerInd τ,
    (principal χ).Intertwines (s.lowerInd τ) e ∧
    ∀ (v : (principal χ).Smooth) (v' : (s.lowerInd τ).Smooth), e v.val = v'.val →
      ∀ g, (s.lowerSpec K).sect τ v' g = 0 ↔
        (∀ m, principalSect χ v (s.block m * g) = 0)

end

/-- Tower properties. -/
structure TowerProps : Prop where
  parInd_iso (τ τ' : ∀ i, HilbRep (MGL (s.size i) K)) (h : ∀ i, (τ i).IsIso (τ' i)) :
    (s.parInd τ).IsIso (s.parInd τ')
  parInd_empty [IsEmpty ι] (τ : ∀ i, HilbRep (MGL (s.size i) K)) :
    (s.parInd τ).IsIso (HilbRep.trivial _)
  parInd_singleton [Unique ι] (τ : ∀ i, HilbRep (MGL (s.size i) K))
    (π : HilbRep (MGL n K))
    (h : ∀ i, (⟨_, τ i⟩ : Σ k, HilbRep (MGL k K)) = ⟨n, π⟩)
    (hK : ∀ (k : MGL.maxK n K) x, ‖π.ρ k x‖ = ‖x‖) :
    (s.parInd τ).IsIso π
  parInd_reindex {κ : Type} [Fintype κ] [LinearOrder κ] (t : Blocks n κ)
    (τ : ∀ i, HilbRep (MGL (s.size i) K))
    (τ' : ∀ j, HilbRep (MGL (t.size j) K))
    (e : ι ≃o κ)
    (h : ∀ i, (⟨_, τ i⟩ : Σ k, HilbRep (MGL k K)) = ⟨_, τ' (e i)⟩) :
    (s.parInd τ).IsIso (t.parInd τ')
  parInd_stages {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
    (t : ∀ i, Blocks (s.size i) (κ i))
    (τ : ∀ i j, HilbRep (MGL ((t i).size j) K)) :
    (s.parInd (fun i => (t i).parInd (τ i))).IsIso
      ((s.refine t).parInd (fun x => τ x.1 x.2))
  principal_stages (χ : Fin n → LocalChar K) : s.PrincipalStages χ

end Blocks

/-- Induction in stages and related properties. -/
class HasArchTower : Prop extends HasArchInd where
  towerProps {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    s.TowerProps K

namespace Blocks

export HasArchTower (towerProps)

end Blocks

end OAI.NumberTheory.Langlands
