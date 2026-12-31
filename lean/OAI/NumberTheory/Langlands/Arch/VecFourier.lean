module

public import OAI.NumberTheory.Langlands.Arch.TestAPI
import OAI.NumberTheory.Langlands.AddCharacter.FourierArch
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
/-! # Fourier transform of archimedean tests -/

namespace OAI.NumberTheory.Langlands.Arch

open scoped SchwartzMap
attribute [local instance low] archAlgebra LocalFld.finiteDimensional

private lemma spec
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] {ι : Type} [Fintype ι]
    {ψ : AddCharacter K} (h : ψ ≠ 1) (f : 𝓢(ι → K, ℂ)) :
    ⇑(vecFT ψ f) = ψ.fourierVec f :=
  vecFT_of_exists ψ (by
    obtain ⟨L, hL⟩ := AddCharacter.fourierVec_exists_clm (ι := ι) h
    exact ⟨L, fun f => (hL f).symm⟩) f

public theorem vecFourier : VecFourier where
  coe_vecFT := spec
  vecFT_vecFT h f x := by
    rw [spec h, spec h]
    exact AddCharacter.fourierVec_twice_arch h (isLocalSB_iff_of_real.mpr ⟨f, rfl⟩) x
  haar_inv _ := AddCharacter.haar_inv _

end OAI.NumberTheory.Langlands.Arch
