module

public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.UDual.FourierComp
import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Energy through any quotient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open Analysis.Langlands MeasureTheory.Langlands

open scoped NNReal

open _root_.MeasureTheory TimeGroup ArithmeticIntersections FundamentalCurve
open scoped ENNReal

variable {B : Base}

def light (T : Tower B) (F : Profile T.K) : ℝ≥0∞ :=
  spectralEnergy T.edgeMeasure (fun z ↦ F.signal z)

open scoped Frobenius
section

variable [HaveWave] [B.Valid] (T : Tower B) [T.Valid]

lemma light_level {q : LieQuotient T.K} {F : Profile T.K} (f : Profile q.G)
    (h : ∀ z, f (TimeGroup.map q.proj z) = F z) :
    light T F = modeEnergy (T.motion q).retainedᶜ (T.motion q).law f.signal := by
  let p := q.proj
  have hp := q.proj_surjective
  let i : UDual q.G → UDual T.K := fun σ ↦ σ.comp p hp
  let g (z) := (f.signal z : ℂ)
  let G (z) := (F.signal z : ℂ)
  have he z : G z = g (TimeGroup.map p z) := by
    unfold G g
    rw [Profile.signal_apply, Profile.signal_apply, h]
    rfl
  have hi : Integrable g (kappa _) := f.signal.integrable.ofReal
  have hI : Integrable G (kappa _) := F.signal.integrable.ofReal

  have hd : ∀ᵐ x : ℝ, Integrable (fun b ↦ g (Multiplicative.ofAdd x,b)) (haarProb _) :=
    hi.prod_right_ae
  have on (σ : UDual q.G) (t) :
      ‖sample G (i σ) t‖ₑ = ‖sample g σ t‖ₑ := by
    have hs : sample G (i σ) t = (i σ).pullMat σ p (sample g σ t) := by
      rw [sample_eq_angFT hI, sample_eq_angFT hi,
        ← angFT_clm _ (integrable_label_fourier hi σ)]
      refine congrFun (angFT_congr_ae ?_) t
      filter_upwards [hd] with x hx
      simp_rw [he]
      exact UDual.fourier_comp hp (σ.char_comp _ _) hx
    rw [hs, ← ofReal_norm, ← ofReal_norm, UDual.norm_pullMat hp (σ.char_comp _ _)]
  have off (ρ : UDual T.K) (hr : ρ ∉ Set.range i) (t) :
      sample G ρ t = 0 := by
    rw [sample_eq_angFT hI]
    refine Eq.trans (congrFun (angFT_congr_ae (g := 0) ?_) t) ?_
    · filter_upwards [hd] with x hx
      simp_rw [he]
      exact UDual.fourier_comp_eq_zero hp
        (fun σ ↦ ⟨i σ, fun h ↦ hr ⟨σ,h⟩, σ.char_comp _ _⟩) hx
    exact angFT_zero_left _

  change spectralEnergy _ G = spectralEnergy (modeMeasure _ _) g
  rw [spectralEnergy_eq, spectralEnergy_eq]
  have inj : Function.Injective i := UDual.comp_injective _ _
  rw [← inj.tsum_eq]
  · refine congrArg _ (tsum_congr fun σ ↦ ?_)
    have ed : (i σ).dim = σ.dim := UDual.dim_comp _ _ _
    have em : T.edgeMeasure (i σ) = modeMeasure (T.motion q).retainedᶜ (T.motion q).law σ := by
      rw [Tower.edgeMeasure, ed, (Tower.push q).freq_eq _ σ (σ.char_comp _ _),
        Tower.freq_lie, modeZ, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
      have hd := σ.dim_pos
      rw [div_mul_div_cancel₀ (by positivity), div_self (by positivity),
        ENNReal.ofReal_one, one_smul]
    simp_rw [on, em, ed]
  · intro ρ hr
    by_contra hn
    exact hr (by simp [off ρ hn])

end

open scoped ComplexConjugate

variable (T : Tower B)

def optic (F : Profile T.K) (z : TimeGroup T.K) : ℂ := F.signal z

lemma optic_integrable (F : Profile T.K) :
    Integrable (optic T F) (kappa _) := F.signal.integrable.ofReal

lemma optic_smul (F : Profile T.K) (s : ℝ≥0) :
    optic T (s • F) = (s:ℂ) • optic T F := by
  funext z
  simp [optic, Profile.signal_smul, Profile.smul_apply, smul_eq_mul]

lemma optic_add (F G : Profile T.K) :
    optic T (F + G) = optic T F + optic T G := by
  funext z
  simp [optic, Profile.signal_add]

lemma light_eq (F : Profile T.K) :
    light T F = spectralEnergy T.edgeMeasure (optic T F) := rfl

lemma light_zero : light T 0 = 0 := by
  rw [light_eq, show optic T 0 = 0 by funext; simp [optic], spectralEnergy_zero]

lemma light_smul (F : Profile T.K) (s : ℝ≥0) :
    light T (s • F) = (s : ℝ≥0∞) ^ 2 * light T F := by
  rw [light_eq, optic_smul, spectralEnergy_smul, light_eq]
  simp [← ofReal_norm]

lemma light_dual (F : Profile T.K) : light T F.dual = light T F := by
  have e : optic T F.dual = (fun z ↦ conj (optic T F z⁻¹)) := by
    funext z
    rw [optic, optic, Profile.signal_dual, Complex.conj_ofReal]
    rfl
  rw [light_eq, light_eq, spectralEnergy_eq, spectralEnergy_eq, e]
  simp_rw [sample_conj_inv (optic_integrable T F), ← ofReal_norm,
    Matrix.frobenius_norm_conjTranspose]

lemma optic_right (F : Profile T.K) (z : TimeGroup T.K) :
    optic T (F.right z) =
      (Real.exp (1/2 * z.1.toAdd):ℂ) • (fun x ↦ optic T F (x*z⁻¹)) := by
  funext x
  change ((F.right z).signal x : ℂ) = _ * (F.signal (x*z⁻¹) : ℂ)
  rw [Profile.signal_right, Profile.smul_apply, Profile.right_apply,
    Real.coe_toNNReal _ (by positivity), Complex.ofReal_mul]

lemma light_right (F : Profile T.K) (z : TimeGroup T.K) :
    light T (F.right z) = ‖(Real.exp (1/2 * z.1.toAdd):ℂ)‖ₑ^2 * light T F := by
  rw [light_eq, optic_right, spectralEnergy_smul,
    spectralEnergy_mul_right _ (optic_integrable T F), light_eq]

lemma pair_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [norm_add_le a b, norm_nonneg (a+b), sq_nonneg (‖a‖-‖b‖)]
  simpa [ENNReal.ofReal_add, ENNReal.ofReal_pow, ENNReal.ofReal_mul]
    using ENNReal.ofReal_le_ofReal h

lemma light_add (F G : Profile T.K) :
    light T (F + G) ≤ 2 * light T F + 2 * light T G := by
  rw [light_eq, light_eq, light_eq, optic_add, spectralEnergy_eq, spectralEnergy_eq,
    spectralEnergy_eq, mul_left_comm (2 : ℝ≥0∞), mul_left_comm (2 : ℝ≥0∞), ← mul_add]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ρ ↦ ?_
  rw [mul_left_comm (2 : ℝ≥0∞), mul_left_comm (2 : ℝ≥0∞) (ρ.dim : ℝ≥0∞), ← mul_add]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left]
  · refine lintegral_mono fun t ↦ ?_
    rw [sample_add (optic_integrable ..) (optic_integrable ..)]
    exact pair_le ..
  · exact measurable_const.mul ((continuous_sample (optic_integrable ..) ρ).enorm.measurable.pow_const _)

open Filter _root_.Topology

def Fleeting (F : ℕ → Profile T.K) : Prop :=
  Tendsto (fun n ↦ light T (F n)) atTop (𝓝 0)

namespace Fleeting

lemma zero : Fleeting T (fun _ ↦ 0) := by simp [Fleeting, light_zero]

variable {T} {F G : ℕ → Profile T.K}

private lemma mult (h : Fleeting T F) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    Tendsto (fun n ↦ c * light T (F n)) atTop (𝓝 0) := by
  unfold Fleeting at h
  simpa [Function.comp_def] using (ENNReal.continuous_const_mul hc).continuousAt.tendsto.comp h

lemma add (hf : Fleeting T F) (hg : Fleeting T G) :
    Fleeting T (fun n ↦ F n + G n) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ ↦ bot_le) (fun _ ↦ light_add ..)
  simpa using (hf.mult 2 (by simp)).add (hg.mult 2 (by simp))

lemma smul (hf : Fleeting T F) (s : ℝ≥0) :
    Fleeting T (fun n ↦ s • F n) := by
  simp_rw [Fleeting, light_smul]; exact hf.mult _ (by finiteness)

lemma right (hf : Fleeting T F) (z : TimeGroup T.K) :
    Fleeting T (fun n ↦ (F n).right z) := by
  simp_rw [Fleeting, light_right]; exact hf.mult _ (by finiteness)

lemma sum {ι : Type*} (s : Finset ι) (U : ι → ℕ → Profile T.K) (h : ∀ i, Fleeting T (U i)) :
    Fleeting T (fun n ↦ ∑ i ∈ s, U i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero T
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h _).add ih

end Fleeting

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
