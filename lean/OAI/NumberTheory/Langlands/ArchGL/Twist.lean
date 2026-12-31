module

public import OAI.NumberTheory.Langlands.ArchGL.Compare
import OAI.NumberTheory.Langlands.ArchIndCenter
import OAI.NumberTheory.Langlands.DetTwist
import OAI.NumberTheory.Langlands.HilbRep.IsIso.Iso
import OAI.NumberTheory.Langlands.HilbDual.DetTwist
import OAI.NumberTheory.Langlands.HilbRep.SmoothTwist

/-!
# The twist input to the recognition theorem
-/

namespace OAI.NumberTheory.Langlands.ArchGL

open Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

private lemma twist_generic {π : HilbRep (MGL n K)} (h : Generic π) (χ : LocalChar K) :
    Generic (π.detTwist χ) := by
  obtain ⟨ψ,hψ,h⟩ := h
  obtain ⟨L,hL,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let e : (π.detTwist χ).Smooth ≃L[ℂ] π.Smooth := (π.sTwistEquiv _).symm
  have nbot {T} (hT : T ∈ wh ψ (π.detTwist χ)) (hne : T ≠ 0) :
      wh ψ (π.detTwist χ) ≠ ⊥ := fun he => hne (by rwa [he, Submodule.mem_bot] at hT)
  refine ⟨ψ,hψ,nbot (T := L.comp e.toContinuousLinearMap) ?_ ?_⟩
  · intro u x
    have : e ((π.detTwist χ).sρ u.1 x) = π.sρ u.1 (e x) := by
      apply HilbRep.Smooth.ext
      change (χ (MGL.det u.1) : ℂ) • π.ρ u.1 (e x).val = π.ρ u.1 (e x).val
      rw [MGL.det_of_mem_unip u.property, map_one]
      exact one_smul ℂ _
    change L (e _) = ψ.whit u * L (e _)
    rw [this, hL]
  · intro he
    apply hn
    ext x
    obtain ⟨x,rfl⟩ := e.surjective x
    exact DFunLike.congr_fun he x

public theorem twistProperties [HasArchInd] : TwistProperties where
  dense h χ hu := (h.of_principal_detTwist χ).trans (HilbDual.rep_detTwist _ χ hu).symm.smoothTo
  generic h χ hu := (twist_generic h χ).transfer (HilbDual.rep_detTwist _ χ hu).smoothTo
  center h := central_eq_of_principal h

end OAI.NumberTheory.Langlands.ArchGL
