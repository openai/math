module

public import OAI.NumberTheory.Langlands.ArchRS.GJ.Principal
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerTransfer

/-!
# Inputs in the GJ and RS argument

These are stated as hypotheses to give modular proofs. Also some
transfer lemmas.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- K-finite smooth vectors. -/
def kSpace (π : HilbRep (MGL n K)) : Submodule ℂ π.Smooth :=
  Submodule.span ℂ {v : π.Smooth | π.KFinite (maxK n K) v}

/-- Peter–Weyl and admissibility properties. -/
class KTools (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] : Prop where
  mem_kSpace {n : ℕ} {π : HilbRep (MGL n K)} {v : π.Smooth} :
    v ∈ kSpace π ↔ π.KFinite (maxK n K) v
  kSpace_stable {n : ℕ} {π : HilbRep (MGL n K)} {v : π.Smooth} (hv : v ∈ kSpace π)
      (k : maxK n K) : π.sρ k.val v ∈ kSpace π
  kSpace_map {n : ℕ} {π σ : HilbRep (MGL n K)} {v : π.Smooth} (hv : v ∈ kSpace π)
      {L : π.Smooth →L[ℂ] σ.Smooth}
      (h : ∀ g v, L (π.sρ g v) = σ.sρ g (L v)) :
    L v ∈ kSpace σ
  dense_kSpace {n : ℕ} (π : HilbRep (MGL n K)) : Dense (kSpace π : Set π.Smooth)
  dense_hilbert {n : ℕ} (π : HilbRep (MGL n K)) :
    Dense (π.sVal '' (kSpace π : Set π.Smooth))
  stable_dense_principal {n : ℕ} {χ : Fin n → LocalChar K}
      {S : Submodule ℂ (principal χ).Smooth} (hs : S ≤ kSpace (principal χ))
      (hk : ∀ v ∈ S, ∀ k : maxK n K, (principal χ).sρ k.val v ∈ S)
      (hd : Dense ((principal χ).sVal '' (S : Set _))) :
    kSpace (principal χ) ≤ S
  kSpace_lift {n : ℕ} {χ : Fin n → LocalChar K} {π : HilbRep (MGL n K)}
      {L : (principal χ).Smooth →L[ℂ] π.Smooth} (hd : DenseRange L)
      (h : ∀ g v, L ((principal χ).sρ g v) = π.sρ g (L v))
      {v} (hv : v ∈ kSpace π) :
    ∃ w ∈ kSpace (principal χ), L w = v

export KTools (mem_kSpace kSpace_stable kSpace_map dense_kSpace kSpace_lift)

variable (K) in
/-- Gaussian density and Fourier closure. -/
class GaussTools : Prop where
  dense_matGauss (m n : ℕ) : Dense (matGauss m n K : Set 𝓢(Matrix (Fin m) (Fin n) K, ℂ))
  dense_vecGauss (n : ℕ) : Dense (vecGauss n K : Set 𝓢(Fin n → K, ℂ))
  ft_matGauss {m n : ℕ} [MeasurableSpace K] [BorelSpace K] {P} (h : P ∈ matGauss m n K) :
    matFT (stdCharacter K) P ∈ matGauss m n K
  ft_vecGauss {n : ℕ} [MeasurableSpace K] [BorelSpace K] {f} (h : f ∈ vecGauss n K) :
    vecFT (stdCharacter K) f ∈ vecGauss n K

export GaussTools (dense_matGauss dense_vecGauss ft_matGauss ft_vecGauss)

/-- Bundle of inputs to the local GJ argument. -/
class Toolkit : Prop where
  archInd : HasArchInd
  growth : ModerateGrowth
  fourier : VecFourier
  tate (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] : LocalTateAt K
  kTools (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] : KTools K
  gauss (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] : GaussTools K
  triAux (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] : GJ.TriAux K
  iwa (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] : GJ.Iwasawa n K
  wc {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] (π : HilbRep (MGL n K)) : GJ.WeakCompact π

namespace Toolkit
attribute [scoped instance] archInd growth fourier tate kTools gauss triAux iwa
end Toolkit

open scoped Toolkit

theorem pairFE [Toolkit] [MeasurableSpace K] [BorelSpace K] (χ : Fin n → LocalChar K)
    {P : GJ.Test n K} (hp : P ∈ matGauss n n K) (a : LocalChar K) :
    GJ.PairFE (principal χ) P (matFT (stdCharacter K) P) a (twistGamma χ a).val :=
  GJ.principal_pairFE χ (Toolkit.wc _) hp (ft_matGauss hp) a

variable [KTools K] {π : HilbRep (MGL n K)} {χ : Fin n → LocalChar K}
    {ψ : AddCharacter K} {T : π.Smooth →L[ℂ] ℂ} {W : MGL n K → ℂ}

lemma kWh_mono (hχ : (principal χ).SmoothTo π) :
    KWhittaker ψ π ≤ KWhittaker ψ (principal χ) := by
  obtain ⟨_, hd, h⟩ := hχ
  apply kWhittaker_of_lift h
  simpa only [← mem_kSpace] using fun _ => kSpace_lift hd h

lemma mem_kWh_iff (hu : WhUnique π) (hψ : ψ ≠ 1)
    (hT : T ∈ wh ψ π) (ht : T ≠ 0) :
    W ∈ KWhittaker ψ π ↔ ∃ v ∈ kSpace π, coeff T v = W := by
  constructor
  · suffices KWhittaker ψ π ≤ (kSpace π).map (coeff T).toLinearMap from fun h => this h
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S, hS, v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := hu ψ hψ T hT ht S hS
    refine ⟨_, (kSpace π).smul_mem c (mem_kSpace.mpr hv), ?_⟩
    change coeff T (c • v) = _
    rw [map_smul, coeff_smul]
  · rintro ⟨v, hv, rfl⟩
    exact coeff_mem_K hT v (mem_kSpace.mp hv)

lemma exists_coeff (hχ : (principal χ).SmoothTo π) (hu : WhUnique (principal χ))
    (hψ : ψ ≠ 1) (hT : T ∈ wh ψ π) (ht : T ≠ 0)
    (hW : W ∈ KWhittaker ψ (principal χ)) :
    ∃ v : π.Smooth, π.KFinite (maxK n K) v ∧ coeff T v = W := by
  obtain ⟨L, hd, h⟩ := hχ
  obtain ⟨v, hv, he⟩ :=
    (mem_kWh_iff hu hψ (comp_mem_wh hT h) (whExact_of_dense hd _ hT ht)).mp hW
  exact ⟨L v, mem_kSpace.mp (kSpace_map hv h), (coeff_comp T h v).symm.trans he⟩

end OAI.NumberTheory.Langlands.ArchRS
