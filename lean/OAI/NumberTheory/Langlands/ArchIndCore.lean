module

public import OAI.NumberTheory.Langlands.Principal
public import OAI.NumberTheory.Langlands.IndSpec.SmoothDefs
public import OAI.LieTheory.Langlands.Lie
public import OAI.NumberTheory.Langlands.LieInstance

/-!
# Properties interface for lower induction

With `[HasArchInd]`, the `IndSpec.Sound` instance applies to lower
parabolic induction. See also `OAI.RepresentationTheory.Langlands.PrincipalDense.Dense` (separate
`PrincipalDense`
interface).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Core properties for lower parabolic induction. -/
class HasArchInd : Prop where
  lower_sound {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
      (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    (s.lowerSpec K).Sound

attribute [instance] HasArchInd.lower_sound

namespace Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {n : ℕ} (χ : Fin n → LocalChar K)

open Blocks

/-- Shorthand for `IndSpec.sect` in the minimal principal series. -/
abbrev principalSect (v : (principal χ).Smooth) (g : MGL n K) : ℂ :=
  ((ones n).lowerSpec K).sect ((ones n).leviLine χ) v g

lemma principalSect_sρ (g) (v : (principal χ).Smooth) (x) :
    principalSect χ ((principal χ).sρ g v) x = principalSect χ v (x * g) :=
  IndSpec.sect_sρ ..

variable [HasArchInd]

lemma principalSect_injective : Function.Injective (principalSect χ) :=
  IndSpec.sect_injective ..

lemma principalSect_lower (p : (ones n).lower K) (v : (principal χ).Smooth) (x) :
    principalSect χ v (p.val * x) =
      (((ones n).lowerSpec K).half p : ℂ) *
      ((ones n).leviChar χ ((ones n).lowerProj p) : ℂ) * principalSect χ v x := by
  rw [mul_assoc]
  exact ((ones n).lowerSpec K).sect_emb ((ones n).leviLine χ) v p x

end Arch
end OAI.NumberTheory.Langlands
