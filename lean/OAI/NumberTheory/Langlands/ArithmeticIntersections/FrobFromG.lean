module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FrobSpectrumTheory.FrobTheory
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.FrobLaw
import OAI.NumberTheory.Langlands.RamPrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectrumMap

/-!
# From canonical Frobenius spectra to spectra for all Galois number fields
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.NumberField _root_.MeasureTheory Filter

variable {K L : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L] [Algebra K L]

private theorem ar_restrict (w : FinPlace L)
    (hr : (w.restrict (algebraMap K L)).ramIdx ℚ = 1) :
    (w.arFrob ℚ).restrictNormal K = (w.restrict (algebraMap K L)).arFrob ℚ := by
  apply FinPlace.arFrob_unique hr
  let σ := w.arFrob ℚ
  intro x
  change ((σ.restrictNormal K) • x - x ^ Nat.card (𝓞 ℚ ⧸
      (w.asIdeal.under (𝓞 K)).under (𝓞 ℚ))) ∈ w.asIdeal.under (𝓞 K)
  rw [Ideal.under_under]
  change algebraMap (𝓞 K) (𝓞 L) _ ∈ w.asIdeal
  have c : algebraMap (𝓞 K) (𝓞 L) ((σ.restrictNormal K) • x) =
      σ • algebraMap (𝓞 K) (𝓞 L) x := by
    apply Subtype.ext
    exact σ.restrictNormal_commutes K x
  rw [map_sub, c, map_pow]
  exact w.isArithFrobAt ℚ _

theorem exists_spectrum_of_extension (S) (hs : IsSpectrum S (frobLaw L)) :
    ∃ h, IsSpectrum S h ∧ MatchesFrob K S h := by
  let f : Gal(L/ℚ) →ₜ* Gal(K/ℚ) :=
    ⟨AlgEquiv.restrictNormalHom K, continuous_of_discreteTopology⟩
  have hf : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective L
  refine ⟨_, hs.push f hf, MatchesFrob.of_cofinite ?_⟩
  filter_upwards [(finite_ramPrimes K).compl_mem_cofinite] with p hp _
  apply (ae_map_iff (map_continuous f).measurable.aemeasurable (Set.toFinite _).measurableSet).mpr
  rw [frobLaw]
  refine Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) ?_
  rw [ae_finsetSum_measure_iff]
  intro w _
  rw [ae_dirac_iff (Set.toFinite _).measurableSet]
  have e : (w.val.restrict (algebraMap K L)).p = p := by
    rw [FinPlace.p_restrict]
    exact w.property
  exact ⟨_, e, ar_restrict _ ((notMem_ramPrimes K p).mp hp _ e)⟩

theorem frobSpectrumTheory_of_gField
    (h : ∀ F : GField, IsSpectrum (ramPrimes F) (frobLaw F)) : FrobSpectrumTheory where
  exists_spectrum K _ _ _ := by
    let j := (IsAlgClosed.lift (R := ℚ) (S := K) (M := AlgClosure ℚ)).toRingHom
    let L := LField.ofEmb j
    let e : K ≃+* L := LField.ofEmbEquiv j
    have g : IsGalois ℚ L :=
      IsGalois.of_equiv_equiv (f := RingEquiv.refl ℚ) (g := e) (Subsingleton.elim ..)
    let F : GField := ⟨L,g⟩
    let : Algebra K F := e.toRingHom.toAlgebra
    exact ⟨_, exists_spectrum_of_extension _ (h F)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
