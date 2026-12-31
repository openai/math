module

public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
import OAI.NumberTheory.Langlands.AddCharacter.AddCharacterLog
import OAI.Analysis.Langlands.PairSchwartz
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import Mathlib.MeasureTheory.Integral.Pi
import OAI.NumberTheory.Langlands.LocalFieldReal

/-!
# Inversion and continuity at archimedean places via Fourier theory for real pairings
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap NNReal ENNReal

namespace OAI.NumberTheory.Langlands

namespace AddCharacter

open Analysis.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℝ K]
  {ψ : AddCharacter K}

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private structure FourierProperties (μ : Measure E) (T : (E → ℂ) → E → ℂ) : Prop where
  clm : ∃ L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ), ∀ f : 𝓢(E, ℂ), T f = ⇑(L f)
  twice : ∃ c : ℝ, 0 < c ∧ ∀ f, Integrable f μ → Integrable (T f) μ →
    Continuous f → ∀ x, T (T f) x = (c : ℂ) * f (-x)

omit [BorelSpace E] in
private theorem FourierProperties.sb {T : (E → ℂ) → E → ℂ} {μ : Measure E}
    (h : FourierProperties μ T) {f} (hf : IsLocalSB f) : IsLocalSB (T f) := by
  obtain ⟨L, hL⟩ := h.clm
  obtain ⟨φ, rfl⟩ := isLocalSB_iff_of_real.mp hf
  exact isLocalSB_iff_of_real.mpr ⟨L φ, (hL φ).symm⟩

omit [LocalFld K] in
private theorem properties (hψ : ψ ≠ 1) (μ : Measure E) [μ.IsAddHaarMeasure]
    (P : E →ₗ[ℝ] E →ₗ[ℝ] K) (sym : ∀ x y, P x y = P y x)
    (sur : ∀ x ≠ 0, Function.Surjective (P x)) :
    FourierProperties μ (fun f y => ∫ x, (ψ (P x y) : ℂ) * f x ∂μ) := by
  let B := P.compr₂ ((2 * Real.pi)⁻¹ • ψ.logLinear.toLinearMap)
  have hB (x y) : Real.fourierChar (B x y) = ψ (P x y) := by
    rw [Real.fourierChar_apply', apply_circleExp]
    change Circle.exp (_ * (_ * _)) = _
    rw [mul_inv_cancel_left₀ (by positivity)]
    rfl
  have flip : B.flip = B := by ext x y; dsimp [B]; rw [sym]
  have inj : Function.Injective B := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    by_contra h
    apply hψ
    refine ext fun z => ?_
    obtain ⟨y, rfl⟩ := sur x h z
    rw [← hB, hx, LinearMap.zero_apply, AddChar.map_zero_eq_one, one_apply]
  have bij : Function.Bijective B :=
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj⟩
  have : B.IsPerfPair := ⟨bij, flip.symm ▸ bij⟩
  have eq : (fun (f : E → ℂ) y => ∫ x, (ψ (P x y) : ℂ) * f x ∂μ) = pairFT B μ := by
    funext f y
    simp only [pairFT, hB]; rfl
  rw [eq]
  obtain ⟨c, hc⟩ := exists_pairNormalization B μ μ
  refine ⟨pairFT_exists_clm _ _, c, hc.pos, fun f hi hj hf x => ?_⟩
  simpa [flip, Complex.real_smul] using hc.inversion' hi hj hf x

end Pair

variable [MeasurableSpace K] [BorelSpace K]

private theorem scalar (hψ : ψ ≠ 1) :
    FourierProperties ψ.haar ψ.fourier :=
  have := LocalFld.finiteDimensional ℝ K
  properties hψ _ (LinearMap.mul ℝ K) mul_comm
    (fun _ hx a => ⟨_, mul_div_cancel₀ a hx⟩)

theorem fourier_exists_clm (hψ : ψ ≠ 1) :
    ∃ L : 𝓢(K, ℂ) →L[ℂ] 𝓢(K, ℂ), ∀ f : 𝓢(K, ℂ), ψ.fourier f = ⇑(L f) :=
  (scalar hψ).clm

theorem fourier_sb_arch (hψ : ψ ≠ 1) {f} (hf : IsLocalSB f) : IsLocalSB (ψ.fourier f) :=
  have := LocalFld.finiteDimensional ℝ K
  (scalar hψ).sb hf

theorem selfDual_arch (hψ : ψ ≠ 1) : ψ.SelfDual ψ.haar := by
  obtain ⟨c, hc, h⟩ := (scalar hψ).twice
  exact selfDual_of_inversion (μ := ψ.haar) hc (fun _ hf =>
    h _ hf.integrable (fourier_sb_arch hψ hf).integrable hf.continuous)

variable {ι : Type*} [Fintype ι]

private theorem vector (hψ : ψ ≠ 1) :
    FourierProperties (Measure.pi (fun _ : ι => ψ.haar)) ψ.fourierVec := by
  classical
  have := LocalFld.finiteDimensional ℝ K
  let P : (ι → K) →ₗ[ℝ] (ι → K) →ₗ[ℝ] K :=
    LinearMap.mk₂ ℝ _ add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul
  refine properties hψ _ P dotProduct_comm ?_
  intro x hx a
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (mt funext hx)
  refine ⟨Pi.single i (a / x i), ?_⟩
  change x ⬝ᵥ _ = _
  rw [dotProduct_single, mul_div_cancel₀ _ hi]

theorem fourierVec_exists_clm (hψ : ψ ≠ 1) :
    ∃ L : 𝓢(ι → K, ℂ) →L[ℂ] 𝓢(ι → K, ℂ),
      ∀ f : 𝓢(ι → K, ℂ), ψ.fourierVec f = ⇑(L f) :=
  (vector hψ).clm

theorem fourierVec_sb_arch (hψ : ψ ≠ 1) {f : (ι → K) → ℂ}
    (hf : IsLocalSB f) : IsLocalSB (ψ.fourierVec f) :=
  have := LocalFld.finiteDimensional ℝ K
  (vector hψ).sb hf

theorem fourierVec_twice_arch (hψ : ψ ≠ 1) {f : (ι → K) → ℂ}
    (hf : IsLocalSB f) (x : ι → K) :
    ψ.fourierVec (ψ.fourierVec f) x = f (-x) := by
  obtain ⟨c, -, h⟩ := (vector (ι := ι) hψ).twice
  -- Determine the constant by a product test.
  obtain ⟨g, hg, h0⟩ := exists_isLocalSB (0 : K)
  let t := fun y : ι → K => ∏ i, g (y i)
  have ht : ψ.fourierVec t = fun y => ∏ i, ψ.fourier g (y i) :=
    ψ.fourierVec_prod (fun _ => g)
  have h2 : ψ.fourier (ψ.fourier g) 0 = 1 := by
    simpa [fourier, h0] using (selfDual_arch hψ).2 _ hg 0
  have hc := h t
    (Integrable.fintype_prod (f := fun _ => g) (fun _ => hg.integrable))
    (by
      rw [ht]
      exact Integrable.fintype_prod (f := fun _ => ψ.fourier g)
        (fun _ => (fourier_sb_arch hψ hg).integrable))
    (continuous_finsetProd _ (fun i _ => hg.continuous.comp (continuous_apply i))) 0
  rw [ht, fourierVec_prod _ (fun _ => ψ.fourier g)] at hc
  have hc' : (c : ℂ) = 1 := by simpa [h2, t, h0] using hc.symm
  rw [h _ hf.integrable (fourierVec_sb_arch hψ hf).integrable hf.continuous, hc', one_mul]

end AddCharacter
end OAI.NumberTheory.Langlands
