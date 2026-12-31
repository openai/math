module

public import OAI.NumberTheory.Langlands.IsLocalSB.SB
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
import Mathlib.MeasureTheory.Integral.Pi
import OAI.NumberTheory.Langlands.UltraSB
import OAI.NumberTheory.Langlands.LocalFieldReal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Formal properties of Fourier integrals
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap NNReal ENNReal

namespace OAI.NumberTheory.Langlands

namespace AddCharacter

variable {ι : Type*} [Fintype ι]

section explicit

variable {R : Type*} [CommRing R] [TopologicalSpace R] [MeasurableSpace R]
  (ψ : AddCharacter R)

section

variable (μ : Measure R) (f : R → ℂ)

theorem fourierWith_smul (c : ℂ) :
    ψ.fourierWith μ (c • f) = c • ψ.fourierWith μ f := by
  ext y
  simp [fourierWith, mul_left_comm _ c, integral_const_mul]

theorem fourierWith_zero_fun : ψ.fourierWith μ 0 = 0 := by
  ext y; simp [fourierWith]

theorem fourierWith_zero : ψ.fourierWith μ f 0 = ∫ x, f x ∂μ := by
  simp [fourierWith]

theorem fourierWith_measure_smul (c : ℝ≥0) :
    ψ.fourierWith (c • μ) f = ((c : ℝ) : ℂ) • ψ.fourierWith μ f := by
  ext y
  simp only [fourierWith, integral_smul_nnreal_measure, Pi.smul_apply]
  rw [NNReal.smul_def, Complex.real_smul, smul_eq_mul]

theorem inv_fourierWith (y : R) :
    ψ⁻¹.fourierWith μ f y = ψ.fourierWith μ f (-y) := by
  simp [fourierWith]

variable {μ} {f} [IsTopologicalRing R] [BorelSpace R]

theorem integrable_fourierWith (hf : Integrable f μ) (y : R) :
    Integrable (fun x => (ψ (x * y) : ℂ) * f x) μ :=
  hf.bdd_mul (c := 1) (by apply Continuous.aestronglyMeasurable; fun_prop) (by simp)

theorem fourierWith_add {g : R → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ψ.fourierWith μ (f + g) = ψ.fourierWith μ f + ψ.fourierWith μ g := by
  ext y
  simp only [fourierWith, Pi.add_apply, mul_add]
  exact integral_add (ψ.integrable_fourierWith hf y) (ψ.integrable_fourierWith hg y)

end

section

variable (μ : Measure (ι → R)) (f : (ι → R) → ℂ)

theorem fourierVecWith_smul (c : ℂ) :
    ψ.fourierVecWith μ (c • f) = c • ψ.fourierVecWith μ f := by
  ext y
  simp [fourierVecWith, mul_left_comm _ c, integral_const_mul]

theorem fourierVecWith_zero_fun : ψ.fourierVecWith μ 0 = 0 := by
  ext y; simp [fourierVecWith]

theorem fourierVecWith_zero : ψ.fourierVecWith μ f 0 = ∫ x, f x ∂μ := by
  simp [fourierVecWith]

theorem fourierVecWith_measure_smul (c : ℝ≥0) :
    ψ.fourierVecWith (c • μ) f = ((c : ℝ) : ℂ) • ψ.fourierVecWith μ f := by
  ext y
  simp only [fourierVecWith, integral_smul_nnreal_measure, Pi.smul_apply]
  rw [NNReal.smul_def, Complex.real_smul, smul_eq_mul]

theorem inv_fourierVecWith (y : (ι → R)) :
    ψ⁻¹.fourierVecWith μ f y = ψ.fourierVecWith μ f (-y) := by
  simp [fourierVecWith]

variable {μ} {f} [IsTopologicalRing R] [BorelSpace R] [SecondCountableTopology R]

theorem integrable_fourierVecWith (hf : Integrable f μ) (y : (ι → R)) :
    Integrable (fun x => (ψ (x ⬝ᵥ y) : ℂ) * f x) μ :=
  hf.bdd_mul (c := 1) (by apply Continuous.aestronglyMeasurable; fun_prop) (by simp)

theorem fourierVecWith_add {g : (ι → R) → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ψ.fourierVecWith μ (f + g) = ψ.fourierVecWith μ f + ψ.fourierVecWith μ g := by
  ext y
  simp only [fourierVecWith, Pi.add_apply, mul_add]
  exact integral_add (ψ.integrable_fourierVecWith hf y) (ψ.integrable_fourierVecWith hg y)

end

end explicit

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K] (ψ : AddCharacter K)

theorem fourier_add {f g : K → ℂ} (hf : IsLocalSB f) (hg : IsLocalSB g) :
    ψ.fourier (f + g) = ψ.fourier f + ψ.fourier g :=
  ψ.fourierWith_add hf.integrable hg.integrable

theorem fourier_smul (f : K → ℂ) (c : ℂ) :
    ψ.fourier (c • f) = c • ψ.fourier f :=
  ψ.fourierWith_smul _ _ _

theorem fourier_zero_fun : ψ.fourier (0 : K → ℂ) = 0 :=
  ψ.fourierWith_zero_fun _

theorem fourierVec_add {f g : (ι → K) → ℂ} (hf : IsLocalSB f) (hg : IsLocalSB g) :
    ψ.fourierVec (f + g) = ψ.fourierVec f + ψ.fourierVec g :=
  ψ.fourierVecWith_add hf.integrable hg.integrable

theorem fourierVec_smul (f : (ι → K) → ℂ) (c : ℂ) :
    ψ.fourierVec (c • f) = c • ψ.fourierVec f :=
  ψ.fourierVecWith_smul _ _ _

theorem fourierVec_zero_fun : ψ.fourierVec (0 : (ι → K) → ℂ) = 0 :=
  ψ.fourierVecWith_zero_fun _

theorem fourier_zero (f : K → ℂ) : ψ.fourier f 0 = ∫ x, f x ∂ψ.haar :=
  ψ.fourierWith_zero _ _

theorem fourierVec_zero (f : (ι → K) → ℂ) :
    ψ.fourierVec f 0 = ∫ x, f x ∂(Measure.pi fun _ => ψ.haar) :=
  ψ.fourierVecWith_zero _ _

theorem fourierVec_prod (f : ι → K → ℂ) :
    ψ.fourierVec (fun x => ∏ i, f i (x i)) =
      fun y => ∏ i, ψ.fourier (f i) (y i) := by
  funext y
  unfold fourierVec fourierVecWith fourier fourierWith
  rw [← integral_fintype_prod_eq_prod]
  have h (g : ι → Circle) : ((∏ i, g i : Circle) : ℂ) = ∏ i, (g i : ℂ) :=
    map_prod Circle.coeHom g _
  simp only [dotProduct, AddCharacter.map_sum, h, Finset.prod_mul_distrib]

end AddCharacter
end OAI.NumberTheory.Langlands

/-! ## Existence of local bump tests -/

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

theorem exists_isLocalSB_support {s : Set K} {x : K} (hs : s ∈ 𝓝 x) :
    ∃ f : K → ℂ, IsLocalSB f ∧ f x = 1 ∧ Function.support f ⊆ s := by
  rcases LocalFld.dichotomy K with h | h
  · let := archAlgebra K
    have := LocalFld.finiteDimensional ℝ K
    obtain ⟨f, hs', hc, hf, -, hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
    have hc' : HasCompactSupport (Complex.ofReal ∘ f) :=
      hc.comp_left Complex.ofReal_zero
    refine ⟨Complex.ofReal ∘ f, isLocalSB_iff_of_real.mpr
      ⟨hc'.toSchwartzMap ?_, rfl⟩, by simp [hx],
      (subset_tsupport _).trans ((tsupport_comp_subset Complex.ofReal_zero f).trans hs')⟩
    exact Complex.ofRealCLM.contDiff.comp hf
  · obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    exact ⟨_, IsLocalSB.indicator (IsUltrametricDist.isOpen_closedBall x hr.ne')
      (isCompact_closedBall _ _) 1, Set.indicator_of_mem (Metric.mem_closedBall_self hr.le) _,
      Set.support_indicator_subset.trans sub⟩

theorem exists_isLocalSB (x : K) :
    ∃ f : K → ℂ, IsLocalSB f ∧ f x = 1 := by
  obtain ⟨f, hf, hx, -⟩ := exists_isLocalSB_support (x := x) univ_mem
  exact ⟨f, hf, hx⟩

end OAI.NumberTheory.Langlands

/-! ## Uniqueness and normalization tools for self-dual Haar -/

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

namespace AddCharacter

variable {ψ : AddCharacter K} {μ ν : Measure K}

omit [LocalFld K] [BorelSpace K] in
theorem fourierWith_twice_smul (c : ℝ≥0) (f : K → ℂ) (x : K) :
    ψ.fourierWith (c • μ) (ψ.fourierWith (c • μ) f) x =
      ((c : ℝ) : ℂ)^2 * ψ.fourierWith μ (ψ.fourierWith μ f) x := by
  rw [fourierWith_measure_smul, fourierWith_measure_smul, fourierWith_smul,
    smul_smul, Pi.smul_apply, smul_eq_mul, sq]

theorem SelfDual.eq_of_test (h : ψ.SelfDual μ) [ν.IsAddHaarMeasure]
    {f : K → ℂ} (hf : IsLocalSB f) {x : K} (hx : f (-x) ≠ 0)
    (ht : ψ.fourierWith ν (ψ.fourierWith ν f) x = f (-x)) :
    ν = μ := by
  have := h.isAddHaarMeasure
  let c := ν.addHaarScalarFactor μ
  have e : ν = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  rw [e, fourierWith_twice_smul, h.2 _ hf] at ht
  have he : ((c : ℝ) : ℂ)^2 = 1 := mul_right_cancel₀ hx (by rwa [one_mul])
  have hsq : c^2 = 1 := by exact_mod_cast he
  have : c = 1 := by simpa using congrArg NNReal.sqrt hsq
  rwa [this, one_smul] at e

theorem SelfDual.unique (h : ψ.SelfDual μ) (h' : ψ.SelfDual ν) :
    μ = ν := by
  have := h.isAddHaarMeasure
  obtain ⟨f, hf, hx⟩ := exists_isLocalSB (0 : K)
  exact h'.eq_of_test hf (by simp [hx]) (h.2 _ hf 0)

theorem SelfDual.haar_eq (h : ψ.SelfDual μ) : ψ.haar = μ :=
  (selfDual_haar_of_exists _ ⟨_, h⟩).unique h

theorem selfDual_of_inversion [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c)
    (h : ∀ f : K → ℂ, IsLocalSB f → ∀ x,
      ψ.fourierWith μ (ψ.fourierWith μ f) x = (c : ℂ) * f (-x)) :
    ψ.SelfDual ψ.haar := by
  let a : ℝ≥0 := ⟨(Real.sqrt c)⁻¹, by positivity⟩
  have ha : 0 < a := NNReal.coe_pos.mp (show 0 < (Real.sqrt c)⁻¹ by positivity)
  apply selfDual_haar_of_exists
  refine ⟨a • μ, ?_⟩
  rw [selfDual_iff_of_borel]
  refine ⟨Measure.IsAddHaarMeasure.smul μ (c := (a : ℝ≥0∞))
    (by positivity) ENNReal.coe_ne_top, fun f hf x => ?_⟩
  have hsq : (a : ℝ)^2 * c = 1 := by
    change (Real.sqrt c)⁻¹ ^ 2 * c = 1
    rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  have hsq' : ((a : ℝ) : ℂ)^2 * c = 1 := by exact_mod_cast hsq
  rw [fourierWith_twice_smul, h _ hf, ← mul_assoc, hsq', one_mul]

end AddCharacter
end OAI.NumberTheory.Langlands
