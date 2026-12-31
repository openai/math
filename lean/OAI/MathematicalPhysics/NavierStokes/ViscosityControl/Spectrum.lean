module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement
public import OAI.Analysis.SequenceSpaces.Lorentz
public import OAI.Analysis.Fourier.WeightedSobolev.HartleyTransform
import OAI.Analysis.Fourier.WeightedSobolev.PhysicalSpace

/-!
# Spectral toolbox for Paper V

Dyadic scales, overlap estimates, a model partition; absolutely convergent
Fourier synthesis and basic band bounds for H² data.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Dyadic scales and annulus overlap (Paper V)
-/

namespace ViscosityControl

open scoped FastVector FastNormed FastLp FastSob

section

open Filter Finset
open scoped ContDiff

/-- Dyadic frequency scale. -/
def dyadicScale (j : ℤ) : ℝ := 2 ^ j

/-- Summable majorant for the overlap estimates. -/
def decay (j : ℤ) : ℝ := dyadicScale (-|j|)

variable {i j : ℤ}

theorem dyadicScale_pos (j : ℤ) : 0 < dyadicScale j := by unfold dyadicScale; positivity

theorem dyadicScale_mono : Monotone dyadicScale := zpow_right_mono₀ (by norm_num)

theorem dyadicScale_neg (j : ℤ) : dyadicScale (-j) = (dyadicScale j)⁻¹ := zpow_neg _ _

theorem dyadicScale_sub (i j : ℤ) : dyadicScale (i - j) =
    dyadicScale i / dyadicScale j := zpow_sub₀ (by norm_num) ..

theorem dyadicScale_succ (j : ℤ) : dyadicScale (j + 1) = 2 * dyadicScale j := by
  unfold dyadicScale
  rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]

theorem norm_freq (ξ : R3) (j : ℤ) : ‖dyadicScale (-j) • ξ‖ = ‖ξ‖ / dyadicScale j := by
  rw [norm_smul, Real.norm_of_nonneg (dyadicScale_pos _).le, dyadicScale_neg, inv_mul_eq_div]

theorem exists_scale {r : ℝ} (hr : 0 < r) : ∃ j, dyadicScale j ≤ r ∧ r < dyadicScale (j + 1) :=
  exists_mem_Ico_zpow hr (by norm_num)

theorem decay_pos (j : ℤ) : 0 < decay j := dyadicScale_pos _

theorem decay_sub_comm (i j : ℤ) : decay (i - j) = decay (j - i) := by
  simp [decay, abs_sub_comm]

theorem decay_sub (h : i ≤ j) : decay (i - j) = dyadicScale i / dyadicScale j := by
  rw [decay, abs_of_nonpos (sub_nonpos.mpr h), neg_neg, dyadicScale_sub]

theorem summable_decay : Summable decay := by
  rw [summable_int_iff_summable_nat_and_neg]
  have := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  simpa [decay, dyadicScale] using this

def mass : ℝ := ∑' j, decay j

theorem mass_pos : 0 < mass :=
  summable_decay.tsum_pos (fun _ => (decay_pos _).le) 0 (decay_pos _)

theorem sum_decay {ι : Type*} (s : Finset ι) {f : ι → ℤ} (hf : Function.Injective f) :
    ∑ i ∈ s, decay (f i) ≤ mass := by
  rw [← sum_image (f := decay) hf.injOn]
  exact summable_decay.sum_le_tsum _ (fun _ _ => (decay_pos _).le)

open Analysis.SequenceSpaces.Lorentz in
/-- Convolution with the decay kernel costs at most its mass on
the auxiliary sequence norm. -/
theorem cost_decay {ι : Type*} [Fintype ι] {n : ι → ℤ} (hn : Function.Injective n)
    {h : ENNReal} (hh : 2 ≤ h)
    {a : ℤ → ℝ} {w : ι → ℝ} {A B C : ℝ} (hc : 0 ≤ C)
    (ha : HasStrongBound a A) (hw : HasStrongBound w B)
    (he : ∀ j, a j ≤ ∑ i, C * decay (j - n i) * w i) :
    size h (cesaroMean (decreasingRearrangement a)) ≤ C * mass * size h (cesaroMean (decreasingRearrangement w)) := by
  refine ha.avg_mul hw hh (mul_nonneg hc mass_pos.le) (fun m => ?_)
  rw [cesaroMean, cesaroMean, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine ha.good.rank_sum_le (φ := id) rfl monotoneOn_id continuous_id (fun s hs => ?_)
  let shifts i := s.image (· - n i)
  let t := univ.biUnion shifts
  let indices l := univ.filter (fun i => l ∈ shifts i)
  have hi l : (indices l).card ≤ s.card := by
    refine card_le_card_of_injOn (fun i => l + n i) ?_ ((add_right_injective l).comp hn).injOn
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_filter.mp hi).2
    simpa using hj
  refine (sum_le_sum (fun j _ => he j)).trans ?_
  calc
    _ = ∑ i, ∑ l ∈ shifts i, C * decay l * w i := by
      rw [sum_comm]
      simp only [shifts, sum_image sub_left_injective.injOn]
    _ = ∑ l ∈ t, ∑ i ∈ indices l, C * decay l * w i := by
      refine sum_comm' (fun i l => ?_)
      rw [show indices l = _ from rfl, mem_filter]
      exact ⟨fun h => ⟨h, mem_biUnion.mpr ⟨i, h⟩⟩, And.left⟩
    _ ≤ ∑ l ∈ t, C * decay l * ∑ j ∈ range (m + 1), decreasingRearrangement w j := by
      refine sum_le_sum (fun l _ => ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hw.good.sum_le_rank rfl monotoneOn_id _ ((hi l).trans hs))
        (mul_nonneg hc (decay_pos _).le)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_decay t Function.injective_id) hc)
        (sum_nonneg (fun _ _ => hw.good.rank_nonneg _))

namespace Dyadic

def sym (χ : _root_.OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Dyadic)
    (j : ℤ) (ξ : R3) : ℂ := χ.symbol (dyadicScale (-j) • ξ)

variable (χ : _root_.OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Dyadic)

theorem compact : HasCompactSupport χ.symbol := by
  obtain ⟨a, b, _, h⟩ := χ.annular
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b)
  intro ξ hξ
  simpa [Metric.mem_closedBall] using (h ξ hξ).2

def schwartz : SchwartzMap R3 ℂ := χ.compact.toSchwartzMap χ.smooth

theorem annulus : ∃ a > 0, ∃ b > 0, ∀ j ξ, χ.sym j ξ ≠ 0 →
    a * dyadicScale j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b * dyadicScale j := by
  obtain ⟨a, b, ha, h⟩ := χ.annular
  refine ⟨a, ha, max 1 b, by positivity, fun j ξ hξ => ?_⟩
  rw [← le_div_iff₀ (dyadicScale_pos _), ← div_le_iff₀ (dyadicScale_pos _), ← norm_freq]
  exact ⟨(h _ hξ).1, (h _ hξ).2.trans (le_max_right ..)⟩

theorem sum_bound : ∃ B : ℝ, 0 < B ∧ ∀ (ξ : R3) (s : Finset ℤ),
    ∑ j ∈ s, ‖χ.sym j ξ‖ ≤ B := by
  obtain ⟨a, ha, b, hb, h⟩ := χ.annulus
  let M := SchwartzMap.seminorm ℝ 0 0 χ.schwartz
  have hM : 0 ≤ M := apply_nonneg _ _
  have hB : 0 < M * (b / a) * mass + 1 := by have := mass_pos; positivity
  refine ⟨_, hB, fun ξ s => ?_⟩
  by_cases hz : ∀ j, χ.sym j ξ = 0
  · simpa [hz] using hB.le
  obtain ⟨n, hn⟩ := not_forall.mp hz
  have ov i j (hij : i ≤ j) (hi : χ.sym i ξ ≠ 0) (hj : χ.sym j ξ ≠ 0) :
      1 ≤ (b / a) * decay (i - j) := by
    rw [decay_sub hij, div_mul_div_comm, one_le_div (mul_pos ha (dyadicScale_pos j))]
    exact (h j ξ hj).1.trans (h i ξ hi).2
  calc
    _ ≤ ∑ j ∈ s, M * (b / a) * decay (j - n) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hz : χ.sym j ξ = 0
      · rw [hz, norm_zero]
        have := decay_pos (j - n)
        positivity
      rw [mul_assoc]
      refine le_trans (χ.schwartz.norm_le_seminorm ℝ _) (le_mul_of_one_le_right hM ?_)
      rcases le_total j n with hj | hj
      · exact ov j n hj hz hn
      · rw [decay_sub_comm]
        exact ov n j hj hn hz
    _ ≤ M * (b / a) * mass := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_decay _ sub_left_injective) (by positivity)
    _ ≤ _ := (lt_add_one _).le

/-- Existence by differencing dilates of a smooth low-frequency cutoff. -/
theorem inhabited : Nonempty _root_.OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Dyadic := by
  let b : ContDiffBump (0 : R3) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : R3 → ℂ := fun ξ => b ξ
  have one (ξ : R3) (h : ‖ξ‖ ≤ 1) : f ξ = 1 := by
    have : ξ ∈ Metric.closedBall 0 b.rIn := by simpa [Metric.mem_closedBall] using h
    simp [f, b.one_of_mem_closedBall this]
  have zero (ξ : R3) (h : 2 ≤ ‖ξ‖) : f ξ = 0 := by
    have : b.rOut ≤ dist ξ 0 := by simpa using h
    simp [f, b.zero_of_le_dist this]
  refine ⟨⟨fun ξ => f ξ - f ((2 : ℝ) • ξ), ?_, ?_, ?_⟩⟩
  · have : ContDiff ℝ ∞ f := by
      exact Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤))
    fun_prop
  · refine ⟨1 / 2, 2, by norm_num, fun ξ h => ?_⟩
    have hd : ‖(2 : ℝ) • ξ‖ = 2 * ‖ξ‖ := by rw [norm_smul]; norm_num
    constructor
    · by_contra! he
      exact h (sub_eq_zero.mpr ((one _ (by linarith)).trans (one _ (by linarith)).symm))
    · by_contra! he
      exact h (sub_eq_zero.mpr ((zero _ he.le).trans (zero _ (by linarith)).symm))
  · intro ξ hξ
    obtain ⟨n, h₁, h₂⟩ := exists_scale (norm_pos_iff.mpr hξ)
    let g (j : ℤ) := f (dyadicScale (-j) • ξ)
    have lo j (h : j < n) : g j = 0 := by
      apply zero
      rw [norm_freq, le_div_iff₀ (dyadicScale_pos j), ← dyadicScale_succ]
      exact (dyadicScale_mono (by omega : j + 1 ≤ n)).trans h₁
    have hi j (h : n < j) : g j = 1 := by
      apply one
      rw [norm_freq, div_le_one (dyadicScale_pos j)]
      exact h₂.le.trans (dyadicScale_mono (by omega))
    suffices HasSum (fun j => g j - g (j - 1)) 1 by
      have eq j : g (j - 1) = f ((2 : ℝ) • dyadicScale (-j) • ξ) := by
        unfold g
        rw [show -(j - 1) = -j + 1 by omega, dyadicScale_succ, mul_smul]
      simp only [eq] at this
      exact this
    have e : ∑ j ∈ ({n, n + 1} : Finset ℤ), (g j - g (j - 1)) = 1 := by
      rw [sum_pair (by omega), add_sub_cancel_right, lo (n - 1) (by omega), hi (n + 1) (by omega)]
      ring
    refine e ▸ hasSum_sum_of_ne_finset_zero ?_
    intro j hj
    simp at hj
    rcases lt_or_gt_of_ne hj.1 with h | h
    · rw [lo _ h, lo _ (by omega), sub_self]
    · rw [hi _ h, hi _ (by omega), sub_self]

end Dyadic

end

/-!
## Frequency synthesis

Basic multiplier bounds used in Paper V, working entirely with
absolutely integrable frequency representations.
-/

open Filter _root_.MeasureTheory
open scoped Real RealInnerProductSpace FourierTransform Topology

namespace Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F G : R3 → E}

def phase (x ξ : R3) : ℂ := Real.fourierChar ⟪ξ, x⟫

/-- Absolute frequency synthesis (inverse Fourier transform). -/
def synth (F : R3 → E) (x : R3) := ∫ ξ, phase x ξ • F ξ

theorem norm_phase (x ξ : R3) : ‖phase x ξ‖ = 1 := by simp [phase]

theorem integrable_phase (hF : Integrable F) (x : R3) :
    Integrable (fun ξ => phase x ξ • F ξ) :=
  hF.bdd_smul (φ := phase x) 1
    (Continuous.aestronglyMeasurable (by unfold phase; fun_prop))
    (Eventually.of_forall fun ξ => (norm_phase x ξ).le)

theorem synth_congr (h : F =ᵐ[volume] G) (x : R3) : synth F x = synth G x :=
  integral_congr_ae (h.mono (by intros; simp_all))

theorem synth_smul (c : ℂ) (F : R3 → E) (x : R3) :
    synth (fun ξ => c • F ξ) x = c • synth F x := by
  simp_rw [synth, smul_comm _ c, integral_smul]

variable (S : SchwartzMap R3 ℂ)

/-- The multiplier at scale `r`. -/
def cut (r : ℝ) (F : R3 → E) (ξ : R3) := S (r • ξ) • F ξ

theorem integrable_cut (r : ℝ) (hF : Integrable F) : Integrable (cut S r F) :=
  hF.bdd_smul (φ := fun ξ => S (r • ξ)) (SchwartzMap.seminorm ℝ 0 0 S)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun _ => S.norm_le_seminorm ℝ _)

/-- L¹ norm in physical space. -/
def kernelMass := ∫ y, ‖𝓕⁻ S y‖

theorem kernelMass_nonneg : 0 ≤ kernelMass S := integral_nonneg fun _ => norm_nonneg _

variable [CompleteSpace E]

open VectorFourier in
theorem synth_cut (r : ℝ) (hF : Integrable F) (x : R3) :
    synth (cut S r F) x = ∫ y, 𝓕⁻ S y • synth F (x - r • y) := by
  let L : R3 →ₗ[ℝ] R3 →ₗ[ℝ] ℝ := (innerₗ R3).compl₂ (r • (LinearMap.id : R3 →ₗ[ℝ] R3))
  let G := fun ξ => phase x ξ • F ξ
  have hL : Continuous (fun p : R3 × R3 => L p.1 p.2) := by
    change Continuous (fun p : R3 × R3 => ⟪p.1, r • p.2⟫)
    fun_prop
  have e₁ (ξ : R3) : fourierIntegral 𝐞 volume L (𝓕⁻ S : SchwartzMap R3 ℂ) ξ = S (r • ξ) := by
    change 𝓕 (𝓕⁻ S) (r • ξ) = _
    rw [FourierTransform.fourier_fourierInv_eq]
  have e₂ (y : R3) : fourierIntegral 𝐞 volume L.flip G y = synth F (x - r • y) := by
    apply integral_congr_ae
    filter_upwards with ξ
    rw [Circle.smul_def]
    change (𝐞 (-⟪y, r • ξ⟫) : ℂ) • phase x ξ • F ξ = _
    have : ⟪ξ, x - r • y⟫ = -⟪y, r • ξ⟫ + ⟪ξ, x⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm y,
        neg_add_eq_sub]
    rw [smul_smul, phase, phase, this, AddChar.map_add_eq_mul, Circle.coe_mul]
  have h := integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (g := G)
    Real.continuous_fourierChar hL (𝓕⁻ S).integrable (integrable_phase hF x)
  simp_rw [e₁, e₂] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun ξ => smul_comm _ _ _)

theorem norm_synth_cut (r : ℝ) (hF : Integrable F) {B : ℝ}
    (h : ∀ x, ‖synth F x‖ ≤ B) (x : R3) :
    ‖synth (cut S r F) x‖ ≤ kernelMass S * B := by
  rw [synth_cut _ _ hF, kernelMass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((𝓕⁻ S).integrable.norm.mul_const _) ?_
  filter_upwards with y
  rw [norm_smul]
  gcongr
  exact h _

omit [CompleteSpace E]

variable (χ : _root_.OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Dyadic)

/-- Absolute synthesis allows reconstruction without any low-frequency ambiguity. -/
theorem hasSum_synth_cut (hF : Integrable F) (x : R3) :
    HasSum (fun j => synth (cut χ.schwartz (dyadicScale (-j)) F) x) (synth F x) := by
  obtain ⟨B, _, hB⟩ := χ.sum_bound
  have hi (s : Finset ℤ) (j) (_ : j ∈ s) :=
    integrable_phase (integrable_cut χ.schwartz (dyadicScale (-j)) hF) x
  simp only [HasSum, synth, ← integral_finsetSum _ (hi _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => B * ‖F ξ‖)
    (.of_forall fun s => (integrable_finsetSum _ (hi s)).1) ?_ (hF.norm.const_mul B) ?_
  · filter_upwards with s
    filter_upwards with ξ
    simp only [cut, ← Finset.smul_sum, ← Finset.sum_smul, norm_smul, norm_phase, one_mul]
    gcongr
    exact (norm_sum_le ..).trans (hB ξ s)
  · filter_upwards [show ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 by rw [ae_iff]; simp] with ξ hξ
    have hp : Tendsto (fun s => ∑ j ∈ s, χ.sym j ξ) atTop (𝓝 1) := χ.partition ξ hξ
    simp only [cut, ← Finset.smul_sum, ← Finset.sum_smul]
    simpa using! (hp.smul_const (F ξ)).const_smul (phase x ξ)

/-! ### From Hartley to complex frequency -/

open HartleySpace.ComplexTheory (a b kernel)

/-- Given Hartley coefficients return the complex Fourier coefficients
(uses the frequency itself and its reflection; see `synth_fromHart`). -/
def fromHart (F : R3 → E) (ξ : R3) :
    E := b • F ξ + a • F (-ξ)

theorem integrable_fromHart (hF : Integrable F) : Integrable (fromHart F) :=
  (hF.smul b).add (hF.comp_neg.smul a)

theorem phase_cas (x ξ : R3) :
    phase x ξ * b + phase x (-ξ) *
      a = (cas x ξ : ℂ) := by
  rw [← kernel, inner_neg_right, neg_neg, phase, phase, inner_neg_left,
    mul_comm _ b, mul_comm _ a, add_comm]

theorem synth_fromHart (hF : Integrable F) (x : R3) :
    synth (fromHart F) x = ∫ ξ, cas x ξ • F ξ := by
  have hi := integrable_phase (hF.comp_neg.smul a) x
  have hi' := integrable_phase (hF.smul b) x
  simp only [Pi.smul_apply] at hi hi'
  unfold synth
  simp_rw [fromHart, smul_add]
  rw [integral_add hi' hi,
    ← integral_neg_eq_self (fun ξ => phase x ξ • a • F (-ξ)),
    ← integral_add hi' hi.comp_neg]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [neg_neg, smul_smul, smul_smul, ← add_smul, phase_cas, Complex.coe_smul]

variable {w : Weight}

def freq (f : HartleySpace w R3) : R3 → C3 :=
  fromHart (fun ξ => ofRealVec ℂ (f.hartleyTransform ξ))

section
variable (hw : 2 ≤ w.order)
include hw

theorem integrable_freq (f : HartleySpace w R3) : Integrable (freq f) :=
  integrable_fromHart ((ofRealVec ℂ).integrable_comp (HartleySpace.integrable_hartleyTransform hw f))

theorem synth_freq (f : HartleySpace w R3) (x : R3) : synth (freq f) x = ofRealVec ℂ (f x) := by
  have h := HartleySpace.integrable_hartleyTransform hw f
  rw [freq, synth_fromHart, ← HartleySpace.integral_eq h, hartleyIntegral,
    ← ContinuousLinearMap.integral_comp_comm _ (HartleySpace.integrable_cas h x)]
  · simp only [map_smul]
  · exact (ofRealVec ℂ).integrable_comp h

theorem norm_synth_freq (f : HartleySpace w R3) (x : R3) : ‖synth (freq f) x‖ = ‖f x‖ := by
  rw [synth_freq hw, norm_ofRealVec]

theorem block_eq (f : HartleySpace w R3) (j : ℤ) (x : R3) :
    χ.block j f x = synth (cut χ.schwartz (dyadicScale (-j)) (freq f)) x := by
  rw [synth_cut _ _ (integrable_freq hw f), SchwartzMap.fourierInv_coe]
  simp_rw [synth_freq hw]
  rfl

end

theorem freq_multiplier {v : Weight} (m : R3 → ℝ) (hm : ∀ ξ, m (-ξ) = m ξ)
    {g : HartleySpace v R3} {f : HartleySpace w R3}
      (h : ∀ᵐ ξ ∂volume, g.hartleyTransform ξ = m ξ • f.hartleyTransform ξ) :
    ∀ᵐ ξ ∂volume, freq g ξ = (m ξ : ℂ) • freq f ξ := by
  filter_upwards [h, volume.measurePreserving_neg.quasiMeasurePreserving.ae h] with ξ h₁ h₂
  simp only [freq, fromHart, h₁, h₂, hm, map_smul, Complex.coe_smul, smul_add,
    smul_comm b (m ξ), smul_comm a (m ξ)]

end Spectrum
end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
