module

public import OAI.NumberTheory.Langlands.ArchRS.Tools
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.HilbRep.SmoothPW
import OAI.NumberTheory.Langlands.SmoothIntegral
import OAI.NumberTheory.Langlands.TildeMeasure
import OAI.NumberTheory.Langlands.LocalIwasawaIntegral
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.HilbRep.PeterWeyl
import OAI.NumberTheory.Langlands.HilbRep.KFinite
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.Admissible
import OAI.NumberTheory.Langlands.Arch.GaussFT
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
import OAI.NumberTheory.Langlands.IsLocalSB.SB

/-!
# Auxiliary inputs
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise _root_.Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

section Measure
variable [MeasurableSpace K] [BorelSpace K]
open GJ

omit [IsArch K] in
lemma iwasawaTool : Iwasawa n K := by
  obtain ⟨c, hc, hm⟩ := exists_borel_auk (du n K) (dt n K) (dk n K) (localHaar n K)
  refine ⟨measurePreserving_contragredient _, c.toNNReal, fun f hf => ?_⟩
  have hi := hm.integrable_comp_of_integrable hf
  rw [← hm.map_eq] at hf ⊢
  rw [integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have hi := (integrable_smul_measure (c := c.toNNReal) (by positivity) ENNReal.coe_ne_top).mp hi
  simp only [Function.comp_def] at hi
  have : SecondCountableTopology (unip n K) :=
    inferInstanceAs (SecondCountableTopology (unip n K : Set (MGL n K)))
  rw [integral_prod _ hi]
  congr 1
  refine integral_congr_ae (hi.prod_right_ae.mono fun k hk => ?_)
  exact integral_prod _ hk

lemma weakCompactTool (π : HilbRep (MGL n K)) : WeakCompact π := by
  intro S hS f hf
  have hi : π.SIntegrable ((localHaar n K).restrict S) f := by
    intro xs
    exact ((π.sVal.comp (π.dρs xs)).continuous.comp hf).continuousOn.integrableOn_compact hS
  exact ⟨_, π.map_sIntegral hi⟩

end Measure

section PeterWeyl

open HilbRep

private lemma kSpace_eq (π : HilbRep (MGL n K)) :
    kSpace π = (π.res (maxK n K)).finitePart.comap π.sVal.toLinearMap :=
  Submodule.span_eq ((π.res (maxK n K)).finitePart.comap π.sVal.toLinearMap)

private lemma dense_kSpace' (π : HilbRep (MGL n K)) :
    Dense (kSpace π : Set π.Smooth) := by
  rw [kSpace_eq]
  exact π.dense_smooth_kFinite (maxK n K)

private lemma kToolsOfAdmissible
    (ha : ∀ {n : ℕ} (χ : Fin n → LocalChar K), ((principal χ).res (maxK n K)).Admissible) :
    KTools K where
  mem_kSpace {n π v} := by rw [kSpace_eq]; rfl
  kSpace_stable {n π v} hv k := by
    rw [kSpace_eq] at hv ⊢
    exact (π.res _).stable_finitePart k hv
  kSpace_map {n π σ v} hv {L} h := by
    rw [kSpace_eq] at hv ⊢
    exact smoothIntertwiner_kFinite (maxK n K) L h (v := v) hv
  dense_kSpace := dense_kSpace'
  dense_hilbert π := π.denseRange_sVal.dense_image π.sVal.continuous (dense_kSpace' π)
  stable_dense_principal {n χ S} hs hk hd := by
    rw [kSpace_eq] at hs ⊢
    let f := (principal χ).sVal.toLinearMap
    rw [(ha χ).finitePart_eq (S := S.map f) hd _ (Submodule.map_le_iff_le_comap.mpr hs)]
    · exact (Submodule.comap_map_eq_of_injective
        (show Function.Injective f from fun _ _ => Smooth.ext) S).le
    · rintro k _ ⟨v, hv, rfl⟩
      exact ⟨_, hk v hv k, rfl⟩
  kSpace_lift {n χ π L} hd h {v} hv := by
    rw [kSpace_eq] at hv ⊢
    exact exists_kFinite_preimage (maxK n K) L h
      (admissible_of_dense_smoothIntertwiner _ _ h (ha _) hd) hd v hv

lemma kTools [HasArchInd] : KTools K :=
  kToolsOfAdmissible (fun χ => principal_admissible χ)

end PeterWeyl

lemma gaussTools [VecFourier] : GaussTools K where
  dense_matGauss := matGauss_dense
  dense_vecGauss := vecGauss_dense
  ft_matGauss := matFT_mem_gauss (stdCharacter_isStd K) (stdCharacter_ne_one K)
  ft_vecGauss := vecFT_mem_gauss (stdCharacter_isStd K) (stdCharacter_ne_one K)

omit [IsArch K] in
lemma triAuxTool [MeasurableSpace K] [BorelSpace K] : GJ.TriAux K where
  std := stdCharacter_ne_one K
  ft f hf := by
    have hn := stdCharacter_ne_one K
    refine ⟨AddCharacter.fourier_sb hn hf, ?_⟩
    simpa [AddCharacter.fourier, AddCharacter.fourierWith] using
      AddCharacter.fourier_twice hn hf 0
  scale a f hf := by
    have j := jacobian_local (stdCharacter K).haar a
    refine ⟨(j.integrable.mpr hf.integrable).mul_const _, ?_⟩
    rw [integral_mul_const, j.integral, mul_comm, ← Complex.real_smul, smul_smul,
      mul_inv_cancel₀ j.pos.ne', one_smul]

end OAI.NumberTheory.Langlands.ArchRS
