module

public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
import OAI.NumberTheory.Langlands.FourierUltra
import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.NumberTheory.Langlands.AddCharacter.FourierArch
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import OAI.NumberTheory.Langlands.FourierChange
import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.NumberTheory.Langlands.LocalFieldTime

/-!
# Local Fourier inversion and naturality
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap NNReal ENNReal

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

namespace AddCharacter

open Langlands

variable {ψ : AddCharacter K} {ι : Type*} [Fintype ι]

theorem selfDual_haar (hψ : ψ ≠ 1) : ψ.SelfDual ψ.haar := by
  rcases LocalFld.dichotomy K with h | h
  · let := archAlgebra K; exact selfDual_arch hψ
  · exact selfDual_ultra hψ

theorem fourier_sb (hψ : ψ ≠ 1) {f} (hf : IsLocalSB f) : IsLocalSB (ψ.fourier f) := by
  rcases LocalFld.dichotomy K with h | h
  · let := archAlgebra K; exact fourier_sb_arch hψ hf
  · exact fourier_sb_ultra hψ hf

theorem fourier_twice (hψ : ψ ≠ 1) {f} (hf : IsLocalSB f) (x : K) :
    ψ.fourier (ψ.fourier f) x = f (-x) :=
  (selfDual_haar hψ).2 _ hf _

theorem fourierVec_sb (hψ : ψ ≠ 1) {f : (ι → K) → ℂ} (hf : IsLocalSB f) :
    IsLocalSB (ψ.fourierVec f) := by
  rcases LocalFld.dichotomy K with h | h
  · let := archAlgebra K; exact fourierVec_sb_arch hψ hf
  · exact (fourierVec_ultra hψ hf).1

theorem fourierVec_twice (hψ : ψ ≠ 1) {f} (hf : IsLocalSB f) (x : ι → K) :
    ψ.fourierVec (ψ.fourierVec f) x = f (-x) := by
  rcases LocalFld.dichotomy K with h | h
  · let := archAlgebra K; exact fourierVec_twice_arch hψ hf x
  · exact (fourierVec_ultra hψ hf).2 x

/-! ### Scaling the character -/

omit [LocalFld K] [BorelSpace K] in
theorem scale_fourierWith (ψ : AddCharacter K) (μ : Measure K)
    (a : K) (f : K → ℂ) (y : K) :
    (ψ.scale a).fourierWith μ f y = ψ.fourierWith μ f (a * y) := by
  simp only [fourierWith, scale_apply, mul_left_comm a]

omit [LocalFld K] [BorelSpace K] in
theorem scale_fourierVecWith (ψ : AddCharacter K) (μ : Measure (ι → K))
    (a : K) (f : (ι → K) → ℂ) (y : ι → K) :
    (ψ.scale a).fourierVecWith μ f y = ψ.fourierVecWith μ f (a • y) := by
  simp only [fourierVecWith, scale_apply, dotProduct_smul, smul_eq_mul]

theorem haar_scale (hψ : ψ ≠ 1) (a : Kˣ) :
    (ψ.scale a).haar = (modulus K a).sqrt • ψ.haar := by
  have hp := modulus_coe_pos K a
  have hp' := NNReal.coe_pos.mp hp
  apply SelfDual.haar_eq
  rw [selfDual_iff_of_borel]
  refine ⟨Measure.IsAddHaarMeasure.smul _
    (c := ((modulus K a).sqrt : ℝ≥0∞)) (by positivity) ENNReal.coe_ne_top,
    fun f hf x => ?_⟩
  have hpC : ((modulus K a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [fourierWith_twice_smul, ← Complex.ofReal_pow, ← NNReal.coe_pow, NNReal.sq_sqrt,
    funext (ψ.scale_fourierWith ψ.haar a f), scale_fourierWith]
  change _ * ψ.fourier (fun y => ψ.fourier f (a * y)) _ = _
  rw [ψ.fourier_mul _ a, mul_inv_cancel_left₀ hpC, Units.inv_mul_cancel_left]
  exact (selfDual_haar hψ).2 _ hf _

theorem haar_inv (ψ : AddCharacter K) : ψ⁻¹.haar = ψ.haar := by
  by_cases h : ψ = 1
  · simp [h]
  simpa [modulus_apply, scale_neg] using haar_scale h (-1)

theorem scale_fourier (hψ : ψ ≠ 1) (a : Kˣ) (f : K → ℂ) (y : K) :
    (ψ.scale a).fourier f y =
      (((modulus K a).sqrt : ℝ) : ℂ) * ψ.fourier f (a * y) := by
  rw [fourier, haar_scale hψ, scale_fourierWith, fourierWith_measure_smul]; rfl

theorem pi_haar_scale (hψ : ψ ≠ 1) (a : Kˣ) :
    Measure.pi (fun _ : ι => (ψ.scale a).haar) =
      (modulus K a).sqrt ^ Fintype.card ι • Measure.pi (fun _ => ψ.haar) := by
  refine Measure.pi_eq fun s _ => ?_
  have sm (x : ℝ≥0) (y : ℝ≥0∞) : x • y = (x : ℝ≥0∞) * y := rfl
  simp only [haar_scale hψ, Measure.smul_apply, Measure.pi_pi, sm, ENNReal.coe_pow,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem scale_fourierVec (hψ : ψ ≠ 1) (a : Kˣ) (f : (ι → K) → ℂ) (y : ι → K) :
    (ψ.scale a).fourierVec f y =
      (((modulus K a).sqrt : ℝ) : ℂ) ^ Fintype.card ι * ψ.fourierVec f ((a : K) • y) := by
  rw [fourierVec, pi_haar_scale hψ, scale_fourierVecWith, fourierVecWith_measure_smul,
    NNReal.coe_pow, Complex.ofReal_pow]; rfl

theorem inv_fourier (ψ : AddCharacter K) (f : K → ℂ) (y : K) :
    ψ⁻¹.fourier f y = ψ.fourier f (-y) := by
  simp only [fourier, haar_inv, inv_fourierWith]

theorem inv_fourierVec (ψ : AddCharacter K) (f : (ι → K) → ℂ) (y : ι → K) :
    ψ⁻¹.fourierVec f y = ψ.fourierVec f (-y) := by
  simp only [fourierVec, haar_inv, inv_fourierVecWith]

/-! ### Transport along isomorphisms -/

variable {L : Type} [NontriviallyNormedField L] [LocalFld L]
  [MeasurableSpace L] [BorelSpace L]
  {φ : AddCharacter L} (e : K ≃+* L) (he : Continuous e)
    (heq : ∀ x, φ (e x) = ψ x)
include he

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L] in
private theorem symm_continuous : Continuous e.symm := by
  have hi : Isometry e := e.toRingHom.isometry_of_continuous_local he
  exact hi.isEmbedding.continuous_iff.mpr (by simp [Function.comp_def, continuous_id'])

include heq

theorem iso_fourierWith (μ : Measure K) (f : L → ℂ) (y : K) :
    φ.fourierWith (μ.map e) f (e y) = ψ.fourierWith μ (f ∘ e) y := by
  have hm : MeasurableEmbedding e :=
    (Homeomorph.mk e.toEquiv he
      (symm_continuous e he)).toMeasurableEquiv.measurableEmbedding
  simp only [fourierWith, hm.integral_map, ← map_mul, heq, Function.comp_apply]

theorem iso_haar (hψ : ψ ≠ 1) : ψ.haar.map e = φ.haar := by
  let E : K ≃ₜ+ L := ⟨e.toAddEquiv, he, symm_continuous e he⟩
  symm
  apply SelfDual.haar_eq
  rw [selfDual_iff_of_borel]
  refine ⟨Measure.isAddHaarMeasure_map _ E.toAddEquiv.toAddMonoidHom he
    e.surjective E.toHomeomorph.map_cocompact.le, fun f hf x => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  have he' : φ.fourierWith (ψ.haar.map e) f ∘ e = ψ.fourierWith ψ.haar (f ∘ e) :=
    funext (iso_fourierWith e he heq _ _)
  rw [iso_fourierWith e he heq, he', ← map_neg]
  exact (selfDual_haar hψ).2 _ (hf.comp E) _

theorem iso_fourier (hψ : ψ ≠ 1) (f : L → ℂ) (y : K) :
    φ.fourier f (e y) = ψ.fourier (f ∘ e) y := by
  rw [fourier, ← iso_haar e he heq hψ]
  exact iso_fourierWith e he heq _ _ _

theorem iso_fourierVec (hψ : ψ ≠ 1) (f : (ι → L) → ℂ) (y : ι → K) :
    φ.fourierVec f (e ∘ y) = ψ.fourierVec (fun x => f (e ∘ x)) y := by
  have hm : MeasurableEmbedding (fun x : ι → K => e ∘ x) :=
    (Homeomorph.piCongrRight (fun _ : ι => Homeomorph.mk e.toEquiv he
      (symm_continuous e he))).toMeasurableEquiv.measurableEmbedding
  have : SigmaFinite (ψ.haar.map e) := by rw [iso_haar e he heq hψ]; infer_instance
  have hp : (Measure.pi (fun _ : ι => ψ.haar)).map (fun x => e ∘ x) =
      Measure.pi (fun _ => φ.haar) := by
    rw [← iso_haar e he heq hψ]; exact Measure.pi_map_pi fun _ => he.aemeasurable
  rw [fourierVec, fourierVecWith, ← hp, hm.integral_map]
  simp only [dotProduct, Function.comp_apply, ← map_mul, ← map_sum, heq]; rfl

end AddCharacter
end OAI.NumberTheory.Langlands
