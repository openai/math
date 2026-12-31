module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeSpectral
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleConv
import OAI.Analysis.Langlands.Corr
import OAI.Analysis.Langlands.Conv
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.GroupTheory.Langlands.FejerExist

/-!
# Spectral energy as autocorrelation cost on tests
The central distribution expansion with a single Fejér factor suffices.
-/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open Analysis.Langlands GroupTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open TimeGroup
open scoped Matrix Real

private lemma int_mul {E : Type*} [RCLike E] {F w : TimeGroup G → E}
    (hF : IsGroupTest F) (hw : Continuous w) :
    Integrable (fun z => w z * F z) (kappa G) :=
  (hw.mul hF.continuous).integrable_of_hasCompactSupport
    hF.hasCompactSupport.mul_left

private lemma int_coeff {F : TimeGroup G → ℂ} (hF : IsGroupTest F) (X : UDual G)
    {w : ℝ → ℂ} (hw : Continuous w) :
    ∫ x, w x * coeff X F x =
      ∫ z, (w z.1.toAdd * X.char z.2⁻¹) * F z ∂kappa G := by
  have hc : Continuous X.char := X.urep.continuous_char
  unfold kappa
  rw [integral_prod _ (int_mul hF (by fun_prop))]
  simp only [coeff, ← integral_const_mul, mul_assoc]
  simp_rw [mul_comm (X.char _)]
  rfl

private lemma ft_coeff {F : TimeGroup G → ℂ} (hF : IsGroupTest F) (X : UDual G) (t : ℝ) :
    angFT (coeff X F) t = (sample F X t).trace := by
  unfold angFT laplace
  simp only [smul_eq_mul]
  rw [int_coeff hF X (by fun_prop)]
  simp only [Matrix.trace, Matrix.diag_apply, sample, Matrix.of_apply]
  simp_rw [show ∀ g, X.char g = ∑ i, X.ρ g i i from fun _ => rfl,
    Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp [mul_comm, mul_assoc]
  · have : Continuous X.ρ := X.urep.continuous_ρ
    exact fun _ _ => int_mul hF (by fun_prop)

variable {F : TimeGroup G → ℝ}

private lemma ft_corr (hF : IsGroupTest F) (X : UDual G) (t : ℝ) :
    angFT (coeff X (fun z => corr F F z)) t =
      hsSq (sample (fun z => F z) X t) := by
  have hi := hF.ofReal.continuous.integrable_of_hasCompactSupport (μ := kappa G)
    hF.ofReal.hasCompactSupport
  rw [ft_coeff (hF.corr hF).ofReal, corr_eq_mulCorr]
  simp_rw [ofReal_mulCorr, mulCorr_eq_mulConv]
  rw [sample_mulConv _ hi, sample_conj_inv hi]
  · simp [hsSq, Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp only [Complex.conj_ofReal]
    exact ((Measure.measurePreserving_inv _).integrable_comp_of_integrable hi)

private lemma pole_weight (hF : IsGroupTest F) :
    ∫ z, Real.exp (z.1.toAdd / 2) * corr F F z ∂kappa G = poleCost F := by
  let f := fun z => F z * Real.exp (-z.1.toAdd / 2)
  let g := fun z => F z * Real.exp (z.1.toAdd / 2)
  have eq z : Real.exp (z.1.toAdd / 2) * corr F F z = corr f g z := by
    unfold corr f g
    rw [← integral_const_mul]
    congr 1
    ext x
    simp [add_div, neg_div, Real.exp_add, Real.exp_neg]
    field_simp
  simp_rw [eq, corr_eq_mulCorr, mulCorr_eq_mulConv]
  simp only [conj_trivial]
  rw [integral_mulConv, integral_inv_eq_self]
  · rfl
  · exact hF.comp_inv.isSignal.mul_continuous (by fun_prop)
  · exact hF.isSignal.mul_continuous (by fun_prop)

private lemma pole_corr (hF : IsGroupTest F) :
    pole (coeff 1 (fun z => corr F F z)) = 2 * poleCost F := by
  rw [pole, int_coeff (hF.corr hF).ofReal _ (by fun_prop)]
  simp_rw [UDual.char_one, Pi.one_apply, mul_one, ← Complex.ofReal_mul, add_mul]
  rw [integral_complex_ofReal, integral_add, pole_weight hF]
  · rw [← integral_inv_eq_self]
    simp [corr_inv, pole_weight hF, two_mul]
  · exact int_mul (hF.corr hF) (by fun_prop)
  · exact int_mul (hF.corr hF) (by fun_prop)

/-- Abstract summation step for nonnegative costs. -/
private lemma sum_weights {k : ℕ → FejerKernel G} (hk : IsFejerApprox k)
    {u : UDual G → ℝ} (hu : ∀ X, 0 ≤ u X) {b : ℝ}
    (ht : Tendsto (fun n => ∑ X ∈ (k n).indices, (k n).weight X * u X) atTop (𝓝 b)) :
    HasSum u b := by
  -- every finite sum ≤ b and every finite approximant ≤ such a sum
  suffices h : ∀ s : Finset (UDual G), ∑ X ∈ s, u X ≤ b by
    refine tendsto_order.2 ⟨fun c hc => ?_,
      fun c hc => Eventually.of_forall fun s => (h s).trans_lt hc⟩
    obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hc)).exists
    filter_upwards [eventually_ge_atTop (k n).indices] with s hs
    exact hn.trans_le ((Finset.sum_le_sum (fun X _ => mul_le_of_le_one_left (hu X)
      ((k n).weight_le X))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hs fun X _ _ => hu X))
  classical
  intro s
  apply le_of_tendsto_of_tendsto' _ ht (f := fun n => ∑ X ∈ s, (k n).weight X * u X)

  · intro n
    rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := s) (s₂ := (k n).indices))
      (f := fun X => (k n).weight X * u X)]
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun X _ _ => mul_nonneg ((k n).weight_nonneg X) (hu X))
    · exact fun X hx hh => mul_eq_zero_of_left
        ((k n).weight_off fun hx' => hh (Finset.mem_inter.mpr ⟨hx, hx'⟩)) _
  · exact tendsto_finsetSum _ fun X _ => by simpa using (hk.tendsto_weight X).mul_const (u X)

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}

private lemma term_eq (hw : IsLieWave S h W) (hF : IsGroupTest F) (X : UDual G) :
    (X.dim : ℝ) * (∫ t, hsSq (sample (fun z => F z) X t) ∂modeMeasure S h X) =
      2 * π * (poleCoeff X * (2 * poleCost F) -
        (W.L (fun z => coeff X (fun a => corr F F a) z.1.toAdd * X.char z.2)).re) := by
  obtain ⟨ha, hb⟩ := test_coeff X (hF.corr hF).ofReal
  rw [hw.char X ha hb, modeWave]
  simp_rw [ft_corr hF, integral_complex_ofReal]
  have hp : (poleCoeff X : ℂ) * pole (coeff X (fun z => corr F F z)) =
      poleCoeff X * (2 * poleCost F) := by
    classical
    by_cases hx : X = 1
    · rw [hx, pole_corr hF]
    · simp [poleCoeff_ite, hx]
  rw [hp]
  norm_cast
  field_simp

  ring

/- Apply `expansion` to autocorrelation. Fourier transform of each coefficient
is squared HS sample up to normalization; pole term gives product. Hence
weighted sums of the nonnegative mode costs converge; as weights tend to one
in [0,1], this gives exact (unweighted) sum. -/
theorem parseval (hw : IsLieWave S h W) (hF : IsGroupTest F) :
    modeEnergy S h F ≠ ⊤ ∧
    (modeEnergy S h F).toReal = poleCost F - W.Lreal (corr F F) / 2 := by
  classical
  obtain ⟨k, hk⟩ := exists_fejerApprox G
  let d X t := hsSq (sample (fun z => F z) X t)
  let u (X : UDual G) := (X.dim : ℝ) * (∫ t, d X t ∂modeMeasure S h X)
  have hd X t : 0 ≤ d X t := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu X : 0 ≤ u X := mul_nonneg (by positivity) (integral_nonneg (hd X))
  let b := 2 * π * (2 * poleCost F - W.Lreal (corr F F))
  have hs : HasSum u b := by
    apply sum_weights hk hu
    have ht := (Complex.continuous_re.tendsto _).comp
      (expansion hw.toIsCentralDistribution hk (hF.corr hF).ofReal)
    simp only [Function.comp_def] at ht
    have ht' := (hk.tendsto_weight 1).mul_const (2 * poleCost F)
    rw [one_mul] at ht'
    refine ((ht'.sub ht).const_mul (2 * π)).congr fun n => ?_
    dsimp only [u, d]
    simp_rw [term_eq hw hF, Complex.re_sum, Complex.re_ofReal_mul]
    have he : (k n).weight 1 =
        ∑ X ∈ (k n).indices, (k n).weight X * poleCoeff X := by
      simp only [poleCoeff_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      exact (ite_eq_left_iff.mpr (fun hn => ((k n).weight_off hn).symm)).symm
    rw [he, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by ring

  have hb : 0 ≤ b := hs.tsum_eq ▸ tsum_nonneg hu
  have hsum : (∑' X, ENNReal.ofReal (u X)) = ENNReal.ofReal b := by
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hu hs.summable]
  have he : modeEnergy S h F = ENNReal.ofReal (1 / (4 * π) * b) := by
    rw [modeEnergy, spectralEnergy, ENNReal.ofReal_mul (by positivity), ← hsum]
    congr 1
    refine tsum_congr fun X => ?_
    have hi : Integrable (d X) (modeMeasure S h X) := by
      obtain ⟨ha, hc⟩ := test_coeff X (hF.corr hF).ofReal
      have h := (hw.spectrum.integrable_angFT X ha hc).re
      simp_rw [ft_corr hF] at h
      exact h
    unfold u
    rw [ ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hd X))]
  rw [he, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  unfold b
  field_simp
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
