module

public import OAI.NumberTheory.BSD.C11.B.Noise
import OAI.NumberTheory.BSD.C11.B.NoiseSmooth
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Constructing noise with finite Fisher information

The fourth power of a bump smoothly vanishes at the boundary.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C10.Noise
namespace Construct

open Filter MeasureTheory
open scoped Topology

structure Base where
  r : ℝ
  pos : 0 < r
  lt : r < 1/4

namespace Base
variable (b : Base)

def h : ContDiffBump (0 : ℝ) := ⟨b.r / 2, b.r, half_pos b.pos, half_lt_self b.pos⟩

lemma Ch : ContDiff ℝ (1 + 1) b.h := b.h.contDiff (n := 2)

lemma radius {x : ℝ} (hx : b.h x ≠ 0) : |x| ≤ b.r := by
  change x ∈ Function.support b.h at hx
  rw [b.h.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact hx.le

lemma compact_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, b.h x = 0 → f x = 0) : Integrable f volume := by
  apply hf.integrable_of_hasCompactSupport
  exact IsCompact.of_isClosed_subset b.h.hasCompactSupport isClosed_closure
    (closure_mono fun x hx => mt (h x) hx)

def Z : ℝ := ∫ x, b.h x ^ 4

lemma zp : 0 < b.Z := by
  have hc := b.Ch.continuous.pow 4
  refine integral_pos_of_integrable_nonneg_nonzero (x := 0) hc
    (b.compact_integrable hc (by intro x hx; simp [hx])) (fun x => by positivity) ?_
  rw [b.h.one_of_mem_closedBall (Metric.mem_closedBall_self b.h.rIn_pos.le)]
  simp

def ρ (x : ℝ) : ℝ := b.h x ^ 4 / b.Z
def ρ₁ (x : ℝ) : ℝ := -deriv b.ρ x
def ρ₂ (x : ℝ) : ℝ := -deriv b.ρ₁ x

lemma nonneg (x : ℝ) : 0 ≤ b.ρ x := div_nonneg (by positivity) b.zp.le
lemma zero_iff {x : ℝ} : b.ρ x = 0 ↔ b.h x = 0 := by simp [ρ, b.zp.ne']
lemma Cr : ContDiff ℝ (1+1) b.ρ := (b.Ch.pow _).div_const _
lemma Cr₁ : ContDiff ℝ 1 b.ρ₁ := b.Cr.deriv'.neg
lemma Cr₂ : Continuous b.ρ₂ := (b.Cr₁.continuous_deriv le_rfl).neg

lemma eq₁ : b.ρ₁ = fun x => -(4 * b.h x ^ 3 * deriv b.h x / b.Z) := by
  funext x
  have hx := (((b.Ch.differentiable (by decide) x).hasDerivAt.fun_pow 4).div_const b.Z).deriv
  unfold ρ₁ ρ
  simpa using congrArg Neg.neg hx

lemma zero₁ {x : ℝ} (hx : b.h x = 0) : b.ρ₁ x = 0 := by rw [b.eq₁]; simp [hx]

lemma zero₂ {x : ℝ} (hx : b.h x = 0) : b.ρ₂ x = 0 := by
  have H := ((((b.Ch.differentiable (by decide) x).hasDerivAt.fun_pow 3).const_mul (4 : ℝ)).mul
    (b.Ch.deriv'.differentiable (by decide) x).hasDerivAt).div_const b.Z
  unfold ρ₂
  rw [b.eq₁, neg_eq_zero]
  simpa [hx] using H.neg.deriv

def clamp : ℝ → Θ := Set.projIcc _ _ (by norm_num)
lemma Ccl : Continuous clamp := continuous_projIcc
lemma clamp_val {x : ℝ} (hx : |x| ≤ 1/4) : (clamp x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem _ (by simpa [neg_div] using abs_le.mp hx))

def law : Measure Θ :=
  (volume.withDensity (fun x => ENNReal.ofReal (b.ρ x))).map clamp

instance : IsProbabilityMeasure b.law where
  measure_univ := by
    have hi := b.compact_integrable b.Cr.continuous fun _ => b.zero_iff.mpr
    rw [law, Measure.map_apply Ccl.measurable MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall b.nonneg)]
    unfold ρ
    rw [integral_div, ← Z, div_self b.zp.ne', ENNReal.ofReal_one]

lemma integrable_law {f : Θ → ℝ} (hf : Measurable f) :
    Integrable f b.law ↔ Integrable (fun x => b.ρ x * f (clamp x)) volume := by
  rw [law, integrable_map_measure hf.aestronglyMeasurable Ccl.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' b.Cr.continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (b.nonneg _), smul_eq_mul, Function.comp_apply]

lemma integral_law {f : Θ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂b.law = ∫ x, b.ρ x * f (clamp x) := by
  rw [law, integral_map Ccl.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul b.Cr.continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (b.nonneg _), smul_eq_mul]

lemma support : ∀ᵐ (x : Θ) ∂b.law, |(x : ℝ)| ≤ b.r := by
  rw [law, ae_map_iff Ccl.measurable.aemeasurable
    (p := fun x : Θ => |(x : ℝ)| ≤ b.r)
    (measurableSet_le measurable_subtype_coe.norm measurable_const),
    ae_withDensity_iff b.Cr.continuous.measurable.ennreal_ofReal]
  refine .of_forall fun x hx => ?_
  have h : b.ρ x ≠ 0 := fun h => hx (by rw [h, ENNReal.ofReal_zero])
  have hy := b.radius (mt b.zero_iff.mpr h)
  rwa [clamp_val (hy.trans b.lt.le)]

def score (x : Θ) := b.ρ₁ x / b.ρ x
def accel (x : Θ) := b.ρ₂ x / b.ρ x

lemma ms : Measurable b.score :=
  (b.Cr₁.continuous.measurable.div b.Cr.continuous.measurable).comp measurable_subtype_coe
lemma ma : Measurable b.accel :=
  (b.Cr₂.measurable.div b.Cr.continuous.measurable).comp measurable_subtype_coe

lemma eqs (x : ℝ) : b.ρ x * b.score (clamp x) = b.ρ₁ x := by
  by_cases h : b.h x = 0
  · rw [b.zero_iff.mpr h, b.zero₁ h, zero_mul]
  · rw [score, clamp_val ((b.radius h).trans b.lt.le),
      mul_div_cancel₀ _ (mt b.zero_iff.mp h)]

lemma eqa (x : ℝ) : b.ρ x * b.accel (clamp x) = b.ρ₂ x := by
  by_cases h : b.h x = 0
  · rw [b.zero_iff.mpr h, b.zero₂ h, zero_mul]
  · rw [accel, clamp_val ((b.radius h).trans b.lt.le),
      mul_div_cancel₀ _ (mt b.zero_iff.mp h)]

lemma ia : Integrable b.accel b.law := by
  rw [b.integrable_law b.ma]
  simp_rw [b.eqa]
  exact b.compact_integrable b.Cr₂ fun _ => b.zero₂

lemma l2 : MemLp b.score 2 b.law := by
  rw [← integrable_norm_rpow_iff b.ms.aestronglyMeasurable (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs]
  rw [b.integrable_law (b.ms.pow_const 2)]
  have eq (x : ℝ) : b.ρ x * b.score (clamp x) ^ 2 =
      (4 * b.h x * deriv b.h x)^2 / b.Z := by
    by_cases h : b.h x = 0
    · simp [ρ, h]
    · rw [score, clamp_val ((b.radius h).trans b.lt.le), b.eq₁, ρ]
      field_simp [b.zp.ne']
  simp_rw [eq]
  apply b.compact_integrable
  · exact (((continuous_const.mul b.Ch.continuous).mul b.Ch.deriv'.continuous).pow _).div_const _
  · intro x hx
    simp [hx]

/-- Weight and the signed density it yields. -/
structure Weight (b : Base) where
  w : Θ → ℝ
  mw : Measurable w
  iw : Integrable w b.law
  d : ℝ → ℝ
  cd : Continuous d
  lift : ∀ x, b.ρ x * w (clamp x) = d x

def one : Weight b :=
  ⟨fun _ => 1, measurable_const, integrable_const _, b.ρ, b.Cr.continuous, fun _ => mul_one _⟩
def W₁ : Weight b :=
  ⟨b.score, b.ms, b.l2.integrable (by norm_num), b.ρ₁, b.Cr₁.continuous, b.eqs⟩
def W₂ : Weight b :=
  ⟨b.accel, b.ma, b.ia, b.ρ₂, b.Cr₂, b.eqa⟩

variable {b}
lemma Weight.zero (w : Weight b) {x} (hx : b.h x = 0) : w.d x = 0 := by
  rw [← w.lift, b.zero_iff.mpr hx, zero_mul]

def plus (t : ℝ) (x : Θ) : Θ := clamp (x + t)
lemma Cplus (t : ℝ) : Continuous (plus t) :=
  Ccl.comp (continuous_subtype_val.add continuous_const)
lemma plus_zero (x : Θ) : plus 0 x = x := by simp [plus, clamp]

lemma shifted (w : Weight b) {f : Θ → ℝ} (hf : Continuous f) (t : ℝ) :
    ∫ x, w.w x * f (plus t x) ∂b.law = ∫ x, w.d (x - t) * f (clamp x) := by
  rw [b.integral_law (f := fun x => w.w x * f (plus t x)) (w.mw.mul (hf.comp (Cplus t)).measurable)]
  refine Eq.trans ?_ ((measurePreserving_add_right volume t).integral_comp
    (MeasurableEquiv.addRight t).measurableEmbedding _)
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [add_sub_cancel_right, ← mul_assoc, w.lift]
  by_cases h : b.h x = 0
  · rw [w.zero h, zero_mul, zero_mul]
  · rw [plus, clamp_val ((b.radius h).trans b.lt.le)]

lemma envelope (w : Weight b) {f : Θ → ℝ} (hf : Continuous f) :
    ∃ g : ℝ → ℝ, Integrable g volume ∧ ∀ x t, t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖w.d (x - t) * f (clamp x)‖ ≤ g x := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      |>.exists_bound_of_continuousOn
        (((w.cd.comp (continuous_fst.sub continuous_snd)).mul
          (hf.comp (Ccl.comp continuous_fst))).continuousOn)
  refine ⟨(Set.Icc (-2) 2).indicator (fun _ => C),
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp)),
    fun x t ht => ?_⟩
  by_cases hx : x ∈ Set.Icc (-2) 2
  · rw [Set.indicator_of_mem hx]
    exact hC (x, t) ⟨hx, ht⟩
  have h : b.h (x - t) = 0 := by
    by_contra h
    have hy := abs_le.mp ((b.radius h).trans b.lt.le)
    exact hx ⟨by linarith only [hy.1, ht.1], by linarith only [hy.2, ht.2]⟩
  rw [w.zero h, zero_mul, norm_zero, Set.indicator_of_notMem hx]

/-- One-coordinate derivative, by translating the signed density. -/
lemma deriv_one (w w' : Weight b) (hd : ∀ x, HasDerivAt w.d (-w'.d x) x)
    {f : Θ → ℝ} (hf : Continuous f) :
    HasDerivAt (fun t => ∫ x, w.w x * f (plus t x) ∂b.law)
      (∫ x, w'.w x * f (plus 0 x) ∂b.law) 0 := by
  obtain ⟨g, ig, hg⟩ := envelope w' hf
  simp_rw [shifted _ hf]
  have hc (w : Weight b) (t : ℝ) : Continuous (fun x => w.d (x - t) * f (clamp x)) :=
    (w.cd.comp (continuous_id.sub continuous_const)).mul (hf.comp Ccl)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => w.d (x - t) * f (clamp x))
    (F' := fun t x => w'.d (x - t) * f (clamp x))
    (by exact Icc_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun t => (hc _ t).aestronglyMeasurable)
    (b.compact_integrable (hc _ _) (fun x hx => by rw [sub_zero, w.zero hx, zero_mul]))
    (hc _ _).aestronglyMeasurable (.of_forall hg) ig (.of_forall fun x t _ => ?_)).2
  apply HasDerivAt.mul_const
  simpa [Function.comp_def] using (hd _).comp t ((hasDerivAt_id' t).const_sub x)

abbrev lawPi (b : Base) (ι : Type) [Fintype ι] := Measure.pi fun _ : ι => b.law

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Function in
lemma update_mp (b : Base) (i : ι) :
    MeasurePreserving (fun p => update p.2 i p.1) (b.law.prod (b.lawPi ι)) (b.lawPi ι) := by
  have hm : Measurable (fun p : Θ × (ι → Θ) => update p.2 i p.1) :=
    ((continuous_update i).comp (continuous_snd.prodMk continuous_fst)).measurable
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : (fun p => update p.2 i p.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (update s i Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨h, h'⟩ j
      by_cases hj : j = i
      · simpa [hj] using h
      · simpa [hj] using h' j
  rw [Measure.map_apply hm (.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, measure_univ, one_mul]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by
    rw [update_of_ne (Finset.ne_of_mem_erase hj)])

open Function

lemma split_integral (i : ι) (w : Weight b) {z : (ι → Θ) → ℝ} (mz : Measurable z)
    (iz : Integrable z (b.lawPi ι)) (hz : ∀ x u, z (update x i u) = z x)
    {f : (ι → Θ) → ℝ} (cf : Continuous f) :
    ∫ x, w.w (x i) * z x * f x ∂b.lawPi ι =
      ∫ t, w.w t * ∫ x, z x * f (update x i t) ∂b.lawPi ι ∂b.law := by
  have hi : Integrable (fun p => w.w p.1 * z p.2 * f (update p.2 i p.1))
      (b.law.prod (b.lawPi ι)) :=
    integrable_weight_cont (w.iw.mul_prod iz)
      (cf.comp ((continuous_update (A := fun _ => Θ) i).comp
        (continuous_snd.prodMk continuous_fst)))
  conv_lhs =>
    rw [← (b.update_mp i).map_eq, integral_map (b.update_mp i).measurable.aemeasurable
      (show Measurable (fun x => w.w (x i) * z x * f x) from
        ((w.mw.comp (measurable_pi_apply i)).mul mz).mul cf.measurable).aestronglyMeasurable]
    simp only [update_self, hz]
    rw [integral_prod _ hi]
    simp only [mul_assoc, integral_const_mul]

/-- Product derivative, with an integrable extra weight in the other coordinates. -/
lemma deriv_pi (i : ι) (w w' : Weight b) (hd : ∀ x, HasDerivAt w.d (-w'.d x) x)
    {f : ℝ → (ι → Θ) → ℝ} (cf : Continuous (f 0))
    (h : ∀ᶠ t in 𝓝 0, ∀ x y, Shifted i t x y → f t x = f 0 y)
    (z : (ι → Θ) → ℝ) (mz : Measurable z)
    (iz : Integrable z (b.lawPi ι)) (hz : ∀ x u, z (update x i u) = z x) :
    HasDerivAt (fun t => ∫ x, w.w (x i) * z x * f t x ∂b.lawPi ι)
      (∫ x, w'.w (x i) * z x * f 0 x ∂b.lawPi ι) 0 := by
  have C : Continuous (fun t => ∫ x, z x * f 0 (update x i t) ∂b.lawPi ι) :=
    continuous_iff_continuousAt.mpr fun _ =>
      continuousAt_integral_weight_mul iz (.of_forall fun _ _ =>
        (cf.comp ((continuous_update (A := fun _ => Θ) i).comp
          (continuous_snd.prodMk continuous_fst))).continuousAt)
  rw [split_integral i w' mz iz hz cf]
  have H := deriv_one w w' hd C
  simp only [plus_zero] at H
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [h, Metric.ball_mem_nhds 0 (sub_pos.mpr b.lt)] with t ht ht'
  have Ct : Continuous (fun x => f 0 (update x i (plus t (x i)))) :=
    cf.comp ((continuous_update i).comp
      (continuous_id.prodMk ((Cplus _).comp (continuous_apply i))))
  have e := split_integral i w mz iz hz Ct
  simp only [update_self, update_idem] at e
  rw [← e]
  apply integral_congr_ae
  have hsupp : ∀ᵐ x ∂b.lawPi ι, |(x i : ℝ)| ≤ b.r :=
    (measurePreserving_eval (fun _ => b.law) i).quasiMeasurePreserving.ae b.support
  filter_upwards [hsupp] with x hx
  refine congrArg (_ * ·) (ht _ _ ⟨?_, fun _ hj => update_of_ne hj _ _⟩)
  rw [update_self]
  refine clamp_val ((abs_add_le _ _).trans ?_)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht'
  linarith only [hx, ht']

lemma d1 (x : ℝ) : HasDerivAt b.one.d (-b.W₁.d x) x := by
  simpa [one, W₁, ρ₁] using (b.Cr.differentiable (by decide) x).hasDerivAt

lemma d2 (x : ℝ) : HasDerivAt b.W₁.d (-b.W₂.d x) x := by
  simpa [W₁, W₂, ρ₂] using (b.Cr₁.differentiable (by decide) x).hasDerivAt

def noise (b : Base) : Noise where
  law := b.law
  prob := inferInstance
  radius := b.r
  radius_pos := b.pos
  radius_lt := b.lt
  support_radius := b.support
  score := b.score
  score_measurable := b.ms
  score_memLp := b.l2
  accel := b.accel
  accel_measurable := b.ma
  accel_integrable := b.ia
  raw₁ i f cf h := by
    classical
    simpa [one, W₁, lawPi] using deriv_pi i _ _ d1 cf h (fun _ => 1)
      measurable_const (integrable_const (μ := b.lawPi _) _) (fun _ _ => rfl)
  raw₂ i j f cf h := by
    classical
    by_cases he : i = j
    · subst j
      simpa [W₁, W₂, lawPi, weightTwo] using deriv_pi i _ _ d2 cf h (fun _ => 1)
        measurable_const (integrable_const (μ := b.lawPi _) _) (fun _ _ => rfl)
    · simpa [one, W₁, lawPi, weightTwo, he] using
        deriv_pi i b.one b.W₁ d1 cf h (fun x => b.score (x j))
          (b.ms.comp (measurable_pi_apply j))
          ((measurePreserving_eval (fun _ => b.law) j).integrable_comp_of_integrable b.W₁.iw)
          (fun _ _ => by rw [update_of_ne (Ne.symm he)])

end Base
end Construct

public theorem noiseExistence : NoiseExistence where
  exists_noise r hr := by
    let b : Construct.Base :=
      ⟨min r (1/8), lt_min hr (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    exact ⟨b.noise, min_le_left _ _⟩

end OAI.NumberTheory.BSD.C10.Noise
