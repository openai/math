module

public import OAI.NumberTheory.Langlands.TimeGroup.Test
public import OAI.GroupTheory.Langlands.CompactGroupFejer
import OAI.GroupTheory.Langlands.FejerExist
import OAI.NumberTheory.Langlands.CompactFourierBasic
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.Distribution
import OAI.LieTheory.Langlands.Approx
import OAI.LieTheory.Langlands.DominatedLeftJets.Integral
import OAI.LieTheory.Langlands.Prod
import OAI.NumberTheory.Langlands.LieAlg.LieProd

/-!
# Determination of a central distribution by characters
Via one-sided compact Fejér convolution then conjugacy averaging exactly on each
finite mode.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open GroupTheory.Langlands LieTheory.Langlands MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

variable {f : TimeGroup G → ℂ}

/-- Coefficient of χρ. -/
def coeff (ρ : UDual G) (f : TimeGroup G → ℂ) (x : ℝ) : ℂ :=
  ∫ g, f (.ofAdd x, g) * ρ.char g⁻¹ ∂haarProb G

private def blur (μ : Measure G) (w : G → ℂ) (f : TimeGroup G → ℂ) (z : TimeGroup G) : ℂ :=
  ∫ g, w g • f (((1, g) : TimeGroup G)⁻¹ * z) ∂μ

private lemma blur_control (hf : IsGroupTest f) (μ : Measure G) [IsFiniteMeasure μ] {w : G → ℂ}
    (hw : Continuous w) :
    DominatedLeftJets μ ∞ (fun g z => w g • f (((1, g) : TimeGroup G)⁻¹ * z)) where
  isC := ae_of_all _ fun g => ((hf.comp_mul_left ((1, g) : TimeGroup G)⁻¹).const_smul (w g)).smooth
  measurable z := (hw.smul (hf.continuous.comp (by fun_prop))).aestronglyMeasurable
  bound d _ _ := by
    refine ⟨univ, univ_mem, fun g => ‖w g‖ * smoothNorm d f, ?_, ae_of_all _ ?_⟩

    · exact (hw.norm.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro g y _ i hi
      rw [leftJet_const_smul ((hf.comp_mul_left _).smooth.isC i), norm_smul,
        leftJet_comp_mul_left]
      exact mul_le_mul_of_nonneg_left (norm_leftJet_le_smoothNorm
        (hf.smooth.isC _) hf.hasCompactSupport hi _) (norm_nonneg _)

private def pad (f : TimeGroup G → ℂ) : Set (TimeGroup G) :=
  (fun z => z.1.toAdd) ⁻¹' ((fun z => z.1.toAdd) '' tsupport f)

omit [MeasurableSpace G] [BorelSpace G] in
private lemma compact_pad (hf : IsGroupTest f) : IsCompact (pad f) :=
  TimeGroup.isProperMap_time.isCompact_preimage (hf.hasCompactSupport.image (by fun_prop))

omit [IsCompactLie G] [BorelSpace G] in
private lemma support_blur (μ : Measure G) (w : G → ℂ) :
    Function.support (blur μ w f) ⊆ pad f := by
  intro z hz
  by_contra h
  apply hz
  unfold blur
  refine (integral_congr_ae (g := fun _ => (0 : ℂ)) (ae_of_all _ fun g => ?_)).trans
    (integral_zero ..)
  have : f (((1, g) : TimeGroup G)⁻¹ * z) = 0 := not_not.mp fun hn =>
    h ⟨_, subset_tsupport f hn, by simp⟩
  exact mul_eq_zero_of_right _ this

private lemma test_blur (hf : IsGroupTest f) (μ : Measure G) [IsFiniteMeasure μ]
    {w : G → ℂ} (hw : Continuous w) : IsGroupTest (blur μ w f) where
  smooth := (blur_control hf μ hw).isC_integral (by simp)
  hasCompactSupport := (compact_pad hf).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (support_blur ..) (compact_pad hf).isClosed)

private lemma blur_limit {k : ℕ → FejerKernel G} (hk : IsFejerApprox k)
    (hf : IsGroupTest f) (d : ℕ) :
    Tendsto (fun n => smoothNorm d (blur (k n).measure (fun _ => 1) f - f)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun g : G => ((1, g) : TimeGroup G)) (𝓝 1) (𝓝 1) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have he := ht.eventually (eventually_leftJet_translate (hf.smooth.isC d)
    hf.hasCompactSupport (show 0 < ε / 3 by positivity))
  filter_upwards [hk.small he (show 0 < ε / 3 by positivity)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (smoothNorm_nonneg d f))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (smoothNorm_nonneg _ _)]
  refine lt_of_le_of_lt (smoothNorm_le ?_) (show 2 * (ε / 3) < ε by linarith)
  intro i hi z
  change ‖leftJet i (fun x => blur (k n).measure (fun _ => 1) f x - f x) z‖ ≤ _
  rw [leftJet_sub ((test_blur hf _ continuous_const).smooth.isC i) (hf.smooth.isC i)]
  unfold blur
  have hle : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [(blur_control hf _ continuous_const).leftJet_integral hle]
  simp only [one_smul, leftJet_comp_mul_left]
  have int : Integrable (fun g => leftJet i f (((1, g) : TimeGroup G)⁻¹ * z)) (k n).measure :=
    ((hf.smooth.continuous_leftJet hle).comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq := integral_sub int (integrable_const (leftJet i f z))
  rw [integral_const, probReal_univ, one_smul] at heq
  rw [← heq]
  refine hn _ _ (fun g => ?_) (fun g hg => hg i hi z)
  rw [two_mul]
  have := norm_leftJet_le_smoothNorm (hf.smooth.isC _) hf.hasCompactSupport hi
  exact (norm_sub_le ..).trans (add_le_add (this _) (this _))

open scoped Matrix Analysis.Langlands.Frobenius

private lemma finite_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {r : G → E} (hr : Continuous r) :
    ∃ (s : Finset G) (w : G → ℂ), ∑ g ∈ s, w g • r g = ∫ g, r g ∂haarProb G := by
  have := FiniteDimensional.complete ℂ E
  let S := Submodule.span ℂ (range r)
  let t (g : G) : S := ⟨r g, Submodule.subset_span ⟨_, rfl⟩⟩
  have := FiniteDimensional.complete ℂ S
  have ht : Continuous t := hr.subtype_mk _
  have mem : (∫ g, r g ∂haarProb G) ∈ S := by
    have hm := S.subtypeL.integral_comp_comm (integrable_haarProb_continuous ht)
    change (∫ g, r g ∂haarProb G) = (↑(∫ g, t g ∂haarProb G) : E) at hm
    rw [hm]
    exact Subtype.property _
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  exact ⟨_, _, hw⟩

/- Average of conjugation operators on a single rep is exactly a finite
weighted sum (finite-dimensional ambient; average lies in span). Thus on this
mode conjugacy averaging of tests also becomes a finite sum; no need to pass
integral through distribution. -/
private lemma quadrature (X : UDual G) : ∃ (s : Finset G) (w : G → ℂ), ∀ k,
    ∑ g ∈ s, w g • X.ρ (g * k * g⁻¹) = (X.char k / X.dim) • 1 := by
  let m := ContinuousLinearMap.mul ℂ X.Mat
  let r (g : G) := (m.flip (X.ρ g⁻¹)).comp (m (X.ρ g))
  have hc : Continuous X.ρ := X.urep.continuous_ρ
  have hr : Continuous r := by unfold r; fun_prop
  obtain ⟨s, w, h⟩ := finite_integral hr
  refine ⟨s, w, fun k => ?_⟩

  have happ g : r g (X.ρ k) = X.ρ (g * k * g⁻¹) := by rw [map_mul, map_mul]; rfl
  simp_rw [← happ, ← smul_apply, ← sum_apply]
  rw [h, ContinuousLinearMap.integral_apply (integrable_haarProb_continuous hr)]
  ext i j : 1
  let φ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  rw [show (∫ g, r g (X.ρ k) ∂haarProb G) i j = φ _ from rfl,
    ← φ.integral_comp_comm (integrable_haarProb_continuous (by fun_prop))]
  simp_rw [happ]
  change ∫ g, X.ρ (g * k * g⁻¹) i j ∂haarProb G = _
  rw [X.integral_ρ_conj]
  simp [Matrix.one_apply]

private lemma quadrature_sum (X : UDual G) : ∃ (s : Finset G) (w : G → ℂ), (∑ g ∈ s, w g) = 1 ∧
    ∀ k a, ∑ g ∈ s, w g * (X.dim * X.char ((g * k * g⁻¹) * a)) = X.char a * X.char k := by
  have hd : (X.dim : ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  obtain ⟨s, w, h⟩ := quadrature X
  suffices hh : ∀ k a, ∑ g ∈ s, w g * (X.dim * X.char ((g * k * g⁻¹) * a)) = X.char a * X.char k by
    refine ⟨s, w, ?_, hh⟩
    specialize hh 1 1
    simp only [mul_one, mul_inv_cancel, show X.char 1 = X.dim from X.urep.char_one,
      ← Finset.sum_mul] at hh
    exact mul_right_cancel₀ (mul_ne_zero hd hd) (hh.trans (one_mul _).symm)
  intro k a
  calc
    _ = (X.dim : ℂ) * Matrix.trace ((∑ g ∈ s, w g • X.ρ (g * k * g⁻¹)) * X.ρ a) := by
      rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_mul_assoc, ← map_mul, Matrix.trace_smul, smul_eq_mul, mul_left_comm]
      rfl
    _ = _ := by
      rw [h, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
      change _ * ((_ / _) * X.char a) = _
      field_simp

private def piece (X : UDual G) (f : TimeGroup G → ℂ) :=
  blur (haarProb G) (fun g => X.dim * X.char g) f

private lemma test_piece (X : UDual G) (hf : IsGroupTest f) : IsGroupTest (piece X f) :=
  test_blur hf _ (continuous_const.mul X.urep.continuous_char)

private lemma piece_eq (X : UDual G) (x : Multiplicative ℝ) (k : G) :
    piece X f (x, k) = ∫ a, (X.dim * X.char (k * a⁻¹)) * f (x, a) ∂haarProb G := by
  unfold piece blur
  conv_lhs =>
    rw [← integral_mul_left_eq_self _ k, ← integral_inv_eq_self]
  simp

private lemma quad_piece (X : UDual G) (hf : IsGroupTest f) :
    ∃ (s : Finset G) (w : G → ℂ), (∑ g ∈ s, w g) = 1 ∧
      (fun z : TimeGroup G => coeff X f z.1.toAdd * X.char z.2) =
        ∑ g ∈ s, w g • (fun z => piece X f ((1, g) * z * (1, g)⁻¹)) := by
  obtain ⟨s, w, hw, h⟩ := quadrature_sum X
  refine ⟨s, w, hw, ?_⟩
  funext ⟨x, k⟩
  simp only [coeff, show Multiplicative.ofAdd x.toAdd = x from rfl, Finset.sum_apply, Pi.smul_apply,
    Prod.mk_mul_mk, Prod.inv_mk, inv_one, one_mul, mul_one, piece_eq, smul_eq_mul]
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [mul_assoc, ← h]
    simp [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

  · have hc : Continuous X.char := X.urep.continuous_char
    have := hf.continuous
    exact fun _ _ => integrable_haarProb_continuous (by fun_prop)

lemma test_coeff_full (X : UDual G) (hf : IsGroupTest f) :
    IsGroupTest (fun z : TimeGroup G => coeff X f z.1.toAdd * X.char z.2) := by
  obtain ⟨_, _, _, h⟩ := quad_piece X hf
  rw [h]
  exact IsGroupTest.sum fun _ _ => ((test_piece X hf).comp_conj _).const_smul _

lemma test_coeff (X : UDual G) (hf : IsGroupTest f) :
    ContDiff ℝ ∞ (coeff X f) ∧ HasCompactSupport (coeff X f) := by
  let φ : Multiplicative ℝ →ₜ* TimeGroup G := ContinuousMonoidHom.inl _ _
  have hp : IsProperMap φ := by
    exact isProperMap_of_comp_of_t2 φ.continuous continuous_fst isProperMap_id
  have hd : (X.dim : ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  have ht := (((test_coeff_full X hf).comp_hom φ hp).const_smul (X.dim : ℂ)⁻¹)
  change IsGroupTest ((X.dim : ℂ)⁻¹ • fun x : Multiplicative ℝ =>
    coeff X f x.toAdd * X.char 1) at ht
  rw [show X.char 1 = X.dim from X.urep.char_one, show (X.dim : ℂ)⁻¹ •
    (fun x : Multiplicative ℝ => coeff X f x.toAdd * X.dim) = (fun x => coeff X f x.toAdd) by
      funext; simp only [Pi.smul_apply, smul_eq_mul]; field_simp] at ht
  exact ⟨isC_real.mp ht.smooth, ht.hasCompactSupport⟩

variable {L : (TimeGroup G → ℂ) → ℂ}

private lemma on_piece (hL : IsCentralDistribution L) (X : UDual G) (hf : IsGroupTest f) :
    L (fun z => coeff X f z.1.toAdd * X.char z.2) = L (piece X f) := by
  obtain ⟨_, _, hw, h⟩ := quad_piece X hf
  rw [h, hL.sum (fun _ _ => ((test_piece X hf).comp_conj _).const_smul _)]
  simp_rw [hL.smul _ ((test_piece X hf).comp_conj _), hL.central _ (test_piece X hf)]
  rw [← Finset.sum_mul, hw, one_mul]

private lemma expand (k : FejerKernel G) (hf : IsGroupTest f) :
    blur k.measure (fun _ => 1) f = ∑ X ∈ k.indices, (k.weight X : ℂ) • piece X f := by
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, piece, blur, one_smul]
  rw [k.integral_eq]
  simp_rw [smul_eq_mul, Complex.real_smul, k.expansion, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [mul_assoc, integral_const_mul]
  · have := hf.continuous
    intro X _
    have : Continuous X.char := X.urep.continuous_char
    exact integrable_haarProb_continuous (by fun_prop)

/- Expand central distribution as limit of weighted finite sums of evaluations
on character tests. First convolve by compact Fejér kernel (`blur_limit`),
expand into modes, and take finite quadrature of conjugacy average in each. -/
theorem expansion (hL : IsCentralDistribution L) {k : ℕ → FejerKernel G}
    (hk : IsFejerApprox k) (hf : IsGroupTest f) :
    Tendsto (fun n => ∑ X ∈ (k n).indices,
      ((k n).weight X : ℂ) * L (fun z => coeff X f z.1.toAdd * X.char z.2))
      atTop (𝓝 (L f)) := by
  have ht : Tendsto (fun n => L (blur (k n).measure (fun _ => 1) f)) atTop (𝓝 (L f)) :=
    hL.tendsto (compact_pad hf)
      (Eventually.of_forall fun n => ⟨test_blur hf _ continuous_const, support_blur ..⟩)
      hf (blur_limit hk hf)
  refine ht.congr fun n => ?_
  rw [expand _ hf, hL.sum (fun X _ => (test_piece X hf).const_smul _)]
  simp_rw [hL.smul _ (test_piece _ hf), on_piece hL _ hf]

omit [MeasurableSpace G] [BorelSpace G] in
theorem dist_ext {L' : (TimeGroup G → ℂ) → ℂ}
    (hL : IsCentralDistribution L) (hL' : IsCentralDistribution L')
    (h : ∀ (ρ : UDual G) (f : ℝ → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      L (fun z => f z.1.toAdd * ρ.char z.2) = L' (fun z => f z.1.toAdd * ρ.char z.2)) :
    EqOnTest L L' := by
  borelize G
  obtain ⟨k, hk⟩ := exists_fejerApprox G
  intro f hf
  apply tendsto_nhds_unique (expansion hL hk hf)
  refine (expansion hL' hk hf).congr fun n => Finset.sum_congr rfl fun X _ => ?_
  rw [h X _ (test_coeff X hf).1 (test_coeff X hf).2]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
