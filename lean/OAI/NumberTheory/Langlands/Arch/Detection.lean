module

public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.Recur
public import OAI.NumberTheory.Langlands.ParabolicLie

/-!
# Open-cell detection (interface)

Intermediate properties used in the proofs of Whittaker uniqueness on principal
series and exact transfer under parabolic induction.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Arch

open MGL

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  (s : Blocks n ι)

/-- Detection by vectors with compactly supported restriction to the open cell. -/
def Detected {τ : HilbRep (∀ i, MGL (s.size i) K)} (T : (s.lowerInd τ).Smooth →L[ℂ] ℂ) : Prop :=
  ∃ v, HasCompactSupport (fun y : s.unipotent K => (s.lowerSpec K).sect τ v y.val) ∧
    T v ≠ 0

/-- A section-lifting map via a fixed bump function. The restriction of any
detectable Whittaker functional along this map yields a nonzero Levi Whittaker
functional. -/
def IsCollar (ψ : AddCharacter K) (β : s.unipotent K → ℂ)
    {τ : HilbRep (∀ i, MGL (s.size i) K)} (P : τ.Smooth →L[ℂ] (s.lowerInd τ).Smooth) : Prop :=
  (∀ v (y : s.unipotent K),
    (s.lowerSpec K).sect τ (P v) y.val = β y • (v : τ)) ∧
  ∀ T ∈ wh ψ (s.lowerInd τ),
    (∀ i (u : unip (s.size i) K) v,
      T (P (τ.sρ (Pi.mulSingle i u.val) v)) = ψ.whit u * T (P v)) ∧
    (Detected s T → T.comp P ≠ 0)

end

class Collar : Prop where
  exists_collar {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
      (s : Blocks n ι) (ψ : AddCharacter K) :
    ∃ β, HasCompactSupport β ∧
      ∀ (τ : HilbRep (∀ i, MGL (s.size i) K)), ∃ P, IsCollar s ψ β (τ := τ) P

/-- Detection theorem for the recursion cell. -/
class StepBoundary : Prop where
  detected {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} (χ : Fin (n + 1) → LocalChar K) (ψ : AddCharacter K) (hψ : ψ ≠ 1) :
    ∀ T ∈ wh ψ (recur χ), T ≠ 0 → Detected (lastBlocks n) T

/-- Detection theorem for the full cell; yields uniqueness on principal series. -/
class PrincipalDetect : Prop where
  detected {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} (χ : Fin n → LocalChar K) (ψ : AddCharacter K) (hψ : ψ ≠ 1) :
    ∀ T ∈ wh ψ (principal χ), T ≠ 0 → Detected (Blocks.ones n) T
  unique {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} (χ : Fin n → LocalChar K) :
    WhUnique (principal χ)

end OAI.NumberTheory.Langlands.Arch
