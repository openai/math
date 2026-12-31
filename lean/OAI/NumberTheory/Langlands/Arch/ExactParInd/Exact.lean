module

public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerTransfer
public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.Blocks.ParInd

/-!
# Whittaker nonvanishing for induced maps (interface)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Arch

open HilbRep

/-- For maps to principal series, preservation of Whittaker nonvanishing passes
to the induced map. We take as explicit hypotheses the characterizing formulas
for the tensor and induced maps. -/
class ExactParInd : Prop where
  exact_map {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (π : ∀ i, HilbRep (MGL (s.size i) K)) (χ : ∀ i, Fin (s.size i) → LocalChar K)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    let σ := fun i => principal (χ i)
    ∀ (T : ∀ i, (π i).Smooth →L[ℂ] (σ i).Smooth)
      (B : (tensor π).Smooth →L[ℂ] (tensor σ).Smooth)
      (A : (s.parInd π).Smooth →L[ℂ] (s.parInd σ).Smooth),
      (∀ (x : ∀ i, (π i).Smooth) (v : (tensor π).Smooth),
        v.val = tensorPure π (fun i => (x i).val) →
        (B v).val = tensorPure σ (fun i => (T i (x i)).val)) →
      (∀ g v, A ((s.parInd π).sρ g v) = (s.parInd σ).sρ g (A v)) →
      (∀ v, (s.lowerSpec K).eval (tensor σ) (A v) = B ((s.lowerSpec K).eval (tensor π) v)) →
      (∀ i, WhExact ψ (T i)) → WhExact ψ A

end OAI.NumberTheory.Langlands.Arch
