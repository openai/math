module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.IndSpec.KUnitary

/-!
# Pairings on induced representations

Interface property for compatibility with taking the Hermitian dual
(not just complex conjugation: the representations need not be unitary).
We spell out the pairing condition here; it is defeq `HilbRep.Paired`.
We suppose the input representation is unitary on the product maximal
compact. The output is as well by `IndSpec.norm_ind_K`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace

namespace Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Preservation of Hermitian dual pairs with the compact-model formula. -/
def LowerDual : Prop :=
  ∀ {τ τ' : HilbRep (∀ i, MGL (s.size i) K)} (e : τ ≃ₗᵢ[ℂ] τ'),
    (∀ m v w, ⟪e (τ.ρ m v), τ'.ρ m w⟫_ℂ = ⟪e v, w⟫_ℂ) →
    (∀ m : ∀ i, MGL (s.size i) K, (∀ i, m i ∈ MGL.maxK _ K) →
      ∀ v, ‖τ.ρ m v‖ = ‖v‖) →
    ∃ E : s.lowerInd τ ≃ₗᵢ[ℂ] s.lowerInd τ',
      (∀ g v w, ⟪E ((s.lowerInd τ).ρ g v), (s.lowerInd τ').ρ g w⟫_ℂ =
        ⟪E v, w⟫_ℂ) ∧
      ∀ (v : (s.lowerInd τ).Smooth) (w : (s.lowerInd τ').Smooth),
        ⟪E v.val, w.val⟫_ℂ =
          (s.lowerSpec K).kMean (fun g =>
            ⟪e ((s.lowerSpec K).sect τ v g), (s.lowerSpec K).sect τ' w g⟫_ℂ)

end Blocks

/-- Pairings interface. -/
class HasArchDual : Prop extends HasArchInd where
  lowerDual {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    s.LowerDual K

namespace Blocks

export HasArchDual (lowerDual)

end Blocks

end OAI.NumberTheory.Langlands
