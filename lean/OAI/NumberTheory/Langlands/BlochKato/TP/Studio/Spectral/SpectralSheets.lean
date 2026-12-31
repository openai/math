module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spectral.SampleLevel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SparseKernel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spectral.SpectrumAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy

/-!
# Spectral input sufficient for padding and energy compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Spectral

open _root_.MeasureTheory ArithmeticIntersections
open scoped ENNReal Real Analysis.Langlands.Frobenius Matrix ComplexConjugate

universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The three properties needed for general padding. -/
structure Sparse (M : UDual G → Measure ℝ) : Prop where
  thin (ρ) : Thin (M ρ).support
  integrable (ρ) : Integrable (fun t : ℝ => ((1+|t|)^2)⁻¹) (M ρ)
  gap (ρ) : (∀ g, ρ.ρ g = 1) → 0 ∉ (M ρ).support

private theorem smul (c : ℝ) (p : Seam G) : signal (c • p) = (c:ℂ) • signal p := by
  ext z : 1
  simp [signal]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def dark (M : UDual G → Measure ℝ) : Submodule ℝ (Seam G) where
  carrier := {p | ∀ ρ t, t ∈ (M ρ).support → sample (signal p) ρ t = 0}
  zero_mem' ρ t _ := by
    rw [show signal (0 : Seam G) = 0 by ext; simp [signal], sample_zero]
  add_mem' {p q} hp hq ρ t ht := by
    rw [show signal (p + q) = signal p + signal q by ext; simp [signal],
      sample_add (signal_int _) (signal_int _), hp ρ t ht, hq ρ t ht, add_zero]
  smul_mem' c p hp ρ t ht := by rw [smul, sample_smul, hp ρ t ht, smul_zero]

private theorem flip (p : Seam G) (ρ : UDual G) (t : ℝ) :
    sample (signal p.flip) ρ t = (sample (signal p) ρ t)ᴴ := by
  rw [← sample_conj_inv (signal_int p)]
  congr 1
  ext z
  simp [signal,Seam.bal_flip]

variable {M : UDual G → Measure ℝ}

private theorem dark_tr (p : Seam G) (hp : p ∈ dark M) (u : ℝ) :
    p.translate u ∈ dark M := by
  have e : signal (p.translate u) = fun z => signal p (z * (Multiplicative.ofAdd (-u), 1)) := by
    ext ⟨x,g⟩
    simp [signal,Seam.bal_translate,advance]
  intro ρ t ht
  rw [e, sample_mul_right (signal_int _), hp ρ t ht, mul_zero]

namespace Sparse

private theorem kernel (h : Sparse M) : SparseKernel (dark M) := by
  intro K
  have many (s : Set (UDual G)) (hs : s.Finite) :
      Thin (⋃ ρ ∈ s, (M ρ).support) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using Thin.empty
    | @insert ρ s _ _ ih =>
      rw [Set.biUnion_insert]
      exact (h.thin ρ).union ih
  refine ⟨_, many _ (finite K), fun p hp d hd e ρ t ht => ?_⟩
  by_contra nz
  have hx : t ∈ (⋃ σ ∈ modes K, (M σ).support) := Set.mem_biUnion (mode hp nz) ht
  obtain ⟨tr,ne⟩ := nonconst nz (d t) (fun g => e g t hx)
  exact ne (hd t hx (fun z => h.gap ρ tr (z ▸ ht)))

private def share (μ : Measure ℝ) := ∫ t : ℝ, ((1+|t|)^2)⁻¹ ∂μ
private def dues (M : UDual G → Measure ℝ) (ρ : UDual G) : ℝ :=
  ρ.dim * (16 * √ρ.dim)^2 * share (M ρ)

private theorem bound (h : Sparse M) (K : OpenNormalSubgroup G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Seam G, p.Level K →
      spectralEnergy M (signal p) ≤ ENNReal.ofReal (C * p.size (1/4) 1 ^ 2) := by
  let s := (finite K).toFinset
  have nn ρ : 0 ≤ dues M ρ := mul_nonneg (by positivity)
    (integral_nonneg (fun t : ℝ => show 0 ≤ ((1+|t|)^2)⁻¹ from by positivity))
  refine ⟨(1/(4*π)) * ∑ ρ ∈ s, dues M ρ, mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => nn i), fun p hp => ?_⟩
  rw [spectralEnergy, mul_assoc, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (nn i) (sq_nonneg _)), tsum_eq_sum (s := s)]
  · apply Finset.sum_le_sum
    intro ρ _
    let D := (16 * √ρ.dim)^2 * p.size (1/4) 1 ^ 2
    have d : 0 ≤ D := by unfold D; positivity
    rw [show dues M ρ * p.size (1/4) 1 ^ 2 = (ρ.dim : ℝ) *
        (∫ t, D * ((1+|t|)^2)⁻¹ ∂M ρ) by rw [integral_const_mul]; unfold dues share D; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ofReal_integral_eq_lintegral_ofReal
        ((h.integrable ρ).const_mul D)
        (Filter.Eventually.of_forall fun t => mul_nonneg d (by positivity))]
    gcongr
    rw [hsSq_eq_norm_sq]
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (sample_decay ..) 2).trans_eq (by unfold D; ring)
  · intro ρ hρ
    have z (t) : sample (signal p) ρ t = 0 := by
      by_contra nz
      exact hρ (by simpa [s] using mode hp nz)
    simp [z,hsSq_eq_norm_sq]

private theorem usable (h : Sparse M) {P : Packets G} (he : P.null = dark M) :
    P.HasEnergy (energy M) where
  nonneg _ := ENNReal.toReal_nonneg
  smul c p := by
    change (spectralEnergy M (signal _)).toReal = _
    rw [Spectral.smul,spectralEnergy_smul,ENNReal.toReal_mul,ENNReal.toReal_pow,
      toReal_enorm,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  flip p := by
    change (spectralEnergy M (signal _)).toReal = (spectralEnergy M (signal _)).toReal
    simp only [spectralEnergy, Spectral.flip, hsSq_eq_norm_sq, Matrix.frobenius_norm_conjTranspose]
  congr {p q} hpq := by
    rw [he] at hpq
    change (spectralEnergy M (signal _)).toReal = (spectralEnergy M (signal _)).toReal
    unfold spectralEnergy
    congr 2
    refine tsum_congr fun ρ => ?_
    congr 1
    apply lintegral_congr_ae
    filter_upwards [(M ρ).support_mem_ae] with t ht
    have hz := hpq ρ t ht
    rw [show signal (p-q) = signal p - signal q by ext; simp [signal],
      sample_sub (signal_int _) (signal_int _), sub_eq_zero] at hz
    rw [hz]
  bound K := by
    obtain ⟨C,hC,b⟩ := h.bound K
    exact ⟨C,hC,fun p hp => ENNReal.toReal_le_of_le_ofReal (by positivity) (b p hp)⟩

theorem packets (pad : SparseKernel.Theorem.{u}) (h : Sparse M) :
    ∃ P : Packets G, Supplies M P ∧ P.Fast := by
  have fl : ∀ p ∈ dark M, p.flip ∈ dark M := by
    intro p hp ρ t ht
    rw [Spectral.flip,hp ρ t ht]
    simp
  obtain ⟨P,e,f⟩ := pad _ h.kernel fl dark_tr
  refine ⟨P,⟨fun p => by rw [e]; rfl, fun p => ?_, h.usable e⟩,f⟩
  obtain ⟨K,hK⟩ := p.exists_level
  obtain ⟨_,-,b⟩ := h.bound K
  exact ((b p hK).trans_lt ENNReal.ofReal_lt_top).ne

end Sparse
end Spectral

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
