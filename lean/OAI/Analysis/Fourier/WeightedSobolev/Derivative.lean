module

public import OAI.Analysis.Fourier.WeightedSobolev.Affine
public import OAI.Analysis.VectorCalculus.PartialDerivatives
import OAI.Analysis.Calculus.JointSpatial.Calculus

/-!
# Differentiation

After some multiplier lemmas and a norm identity, we compare classical
differentiation to the multiplier `Fourier.WeightedSobolev.HartleySpace.partialDeriv`. Apply the pointwise-Banach
comparison (`Pointwise`) twice: to a field translated along a coordinate,
and its Hartley representation.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

section

open Set
open scoped ENNReal

/-!
## Banach derivatives via pointwise derivatives

Suppose a Banach space has an injective continuous linear map into Lᵖ.
For a curve and a proposed (continuous) derivative we can prove the
derivative identity using pointwise representatives in Lᵖ.

Indeed, to prove the fundamental theorem of calculus identity, take
Riemann sums in the Banach space and in the pointwise representation.
Their limits must agree by convergence a.e. on a subsequence.

In the other direction, if the Banach derivative and pointwise derivatives
both exist they must agree a.e., by the same subsequence argument applied
to slopes.
-/

namespace WeightedSobolev.Pointwise

open scoped FastNormed FastLp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ}

/-! ## A basic Riemann sum -/

open intervalIntegral

theorem integral_error [CompleteSpace X] {f : ℝ → X} (hf : ContinuousOn f (uIcc a b))
    {ε : ℝ} (h : ∀ t ∈ uIcc a b, dist (f t) (f a) ≤ ε) :
    ‖(∫ t in a..b, f t) - (b - a) • f a‖ ≤ ε * |b - a| := by
  rw [← intervalIntegral.integral_const, ← integral_sub hf.intervalIntegrable
    intervalIntegrable_const]
  exact norm_integral_le_of_norm_le_const fun t ht =>
    (dist_eq_norm ..).symm.trans_le (h t (uIoc_subset_uIcc ht))

def node (a b : ℝ) (n k : ℕ) : ℝ := AffineMap.lineMap a b ((k : ℝ) / n)

theorem node_mem {k n : ℕ} (h : k ≤ n) : node a b n k ∈ uIcc a b := by
  rw [← segment_eq_uIcc]
  exact lineMap_mem_segment ℝ _ _
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

theorem node_step (n k : ℕ) : node a b n (k + 1) - node a b n k = (b - a) / n := by
  unfold node
  rw [AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring, Nat.cast_add, Nat.cast_one]
  ring

def riemann (a b : ℝ) (n : ℕ) (f : ℝ → X) : X :=
  ∑ k ∈ Finset.range n, ((b - a) / n) • f (node a b n k)

theorem tendsto_riemann [CompleteSpace X] {f : ℝ → X} (hf : ContinuousOn f (uIcc a b)) :
    Tendsto (fun n => riemann a b n f) atTop (𝓝 (∫ t in a..b, f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨η, hη, he⟩ := exists_pos_mul_lt hε |b - a|
  rw [mul_comm] at he
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_uIcc.uniformContinuousOn_of_continuous hf) _ hη
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (b - a)).abs.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < δ by simpa using hδ))] with n hn hstep
  let p := node a b n
  have hsub (k) (hk : k < n) : uIcc (p k) (p (k + 1)) ⊆ uIcc a b :=
    uIcc_subset_uIcc (node_mem hk.le) (node_mem hk)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs := sum_integral_adjacent_intervals (μ := volume)
    (fun k hk => (hf.mono (hsub k hk)).intervalIntegrable)
  rw [show p 0 = a by simp [p, node], show p n = b by simp [p, node, hn']] at hs
  rw [← hs, riemann, dist_comm]
  refine (dist_sum_sum_le_of_le _ (d := fun _ => η * |(b - a) / n|) ?_).trans_lt ?_
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [dist_eq_norm, ← node_step n k]
    refine integral_error (hf.mono (hsub k hk')) fun t ht =>
      (hu t (hsub k hk' ht) _ (node_mem hk'.le) ?_).le
    rw [dist_comm]
    refine (Real.dist_left_le_of_mem_uIcc ht).trans_lt ?_
    unfold p
    rwa [dist_comm, Real.dist_eq, node_step]
  · rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_div, Nat.abs_cast,
      mul_left_comm, mul_div_cancel₀ _ hn']

theorem hasDerivWithinAt_of_integral [CompleteSpace X] {F G : ℝ → X} {s : Set ℝ}
    (hs : OrdConnected s) (ha : a ∈ s) (hc : ContinuousOn G s)
    (h : ∀ b ∈ s, F b - F a = ∫ t in a..b, G t) :
    HasDerivWithinAt F (G a) s a := by
  refine HasDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hc a ha) _ hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ)]
    with b hb he
  rw [h b hb]
  have hu := hs.uIcc_subset ha hb
  refine integral_error (hc.mono hu) (fun t ht => (hd (hu ht) ?_).le)
  rw [dist_comm]
  exact (Real.dist_left_le_of_mem_uIcc ht).trans_lt (by rw [dist_comm]; exact he)

/-! ## Lᵖ representatives -/

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (J : X →L[ℝ] Lp E p μ)

/-- Pointwise limit and Banach limit agree. -/
theorem ae_limit {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {F : ι → X} {u : X} (hu : Tendsto F l (𝓝 u))
    {f : ι → α → E} (hf : ∀ i, (J (F i) : α → E) =ᵐ[μ] f i)
    {g : α → E} (hg : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    (J u : α → E) =ᵐ[μ] g := by
  obtain ⟨i, hi, h⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((J.continuous.tendsto u).comp hu)).exists_seq_tendsto_ae'
  have he : ∀ᵐ x ∂μ, ∀ n, J (F (i n)) x = f (i n) x :=
    ae_all_iff.mpr fun _ => hf _
  filter_upwards [h, he, hg] with x h he hg
  exact tendsto_nhds_unique (h.congr he) (hg.comp hi)

variable {F : ℝ → X} {f : ℝ → α → E}

/-- If Banach and pointwise derivatives exist they agree. -/
theorem ae_deriv {u : X} (hu : HasDerivAt F u a)
    (hf : ∀ t, (J (F t) : α → E) =ᵐ[μ] f t)
    {g : α → E} (hg : ∀ᵐ x ∂μ, HasDerivAt (fun t => f t x) (g x) a) :
    (J u : α → E) =ᵐ[μ] g := by
  refine ae_limit J (f := fun b x => slope (fun t => f t x) a b) hu.tendsto_slope
    (fun b => ?_) (hg.mono fun _ h => h.tendsto_slope)
  simp only [slope_def_module, map_smul, map_sub]
  exact (Lp.coeFn_smul ..).trans
    (((Lp.coeFn_sub ..).trans ((hf b).sub (hf a))).const_smul _)

theorem ae_sum {ι : Type*} (s : Finset ι) {F : ι → X} {f : ι → α → E}
    (h : ∀ i ∈ s, (J (F i) : α → E) =ᵐ[μ] f i) :
    (J (∑ i ∈ s, F i) : α → E) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  rw [map_sum]
  refine (Lp.coeFn_finsetSum ..).trans ?_
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr h] with x hx
  exact (Finset.sum_apply ..).trans (Finset.sum_congr rfl hx)

variable [CompleteSpace X] [CompleteSpace E]

theorem ae_intervalIntegral (hF : ContinuousOn F (uIcc a b))
    (hf : ∀ t ∈ uIcc a b, (J (F t) : α → E) =ᵐ[μ] f t)
    (hc : ∀ᵐ x ∂μ, ContinuousOn (fun t => f t x) (uIcc a b)) :
    (J (∫ t in a..b, F t) : α → E) =ᵐ[μ] fun x => ∫ t in a..b, f t x := by
  refine ae_limit J (f := fun n x => riemann a b n (fun t => f t x)) (tendsto_riemann hF)
    (fun n => ?_) (hc.mono fun _ hx => tendsto_riemann hx)
  unfold riemann
  refine ae_sum J _ (f := fun k x => ((b - a) / n) • f (node a b n k) x) (fun k hk => ?_)
  rw [map_smul]
  exact (Lp.coeFn_smul ..).trans ((hf _ (node_mem (Finset.mem_range.mp hk).le)).const_smul _)

variable {G : ℝ → X} {g : ℝ → α → E}

/-- From pointwise derivatives to Banach derivatives. The pointwise
representatives are assumed differentiated at the endpoints as well,
using some extension which need not represent the Banach curve outside
the interval. -/
theorem hasDerivWithinAt (hJ : Function.Injective J)
    {s : Set ℝ} (hs : OrdConnected s) (hG : ContinuousOn G s)
    (hf : ∀ t ∈ s, (J (F t) : α → E) =ᵐ[μ] f t)
    (hg : ∀ t ∈ s, (J (G t) : α → E) =ᵐ[μ] g t)
    (hc : ∀ᵐ x ∂μ, ContinuousOn (fun t => g t x) s)
    (hd : ∀ᵐ x ∂μ, ∀ t ∈ s, HasDerivAt (fun t => f t x) (g t x) t)
    (ha : a ∈ s) : HasDerivWithinAt F (G a) s a := by
  refine hasDerivWithinAt_of_integral hs ha hG (fun b hb => hJ (Lp.ext ?_))
  have hu := hs.uIcc_subset ha hb
  rw [map_sub]
  refine ((Lp.coeFn_sub ..).trans ((hf b hb).sub (hf a ha))).trans ?_
  refine EventuallyEq.trans ?_ (ae_intervalIntegral J (hG.mono hu)
    (fun t ht => hg t (hu ht)) (hc.mono fun _ h => h.mono hu)).symm
  filter_upwards [hc, hd] with x hc hd
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => hd _ (hu ht)) (hc.mono hu).intervalIntegrable).symm

theorem hasDerivAt (hJ : Function.Injective J) (hG : Continuous G)
    (hf : ∀ t, (J (F t) : α → E) =ᵐ[μ] f t)
    (hg : ∀ t, (J (G t) : α → E) =ᵐ[μ] g t)
    (hc : ∀ᵐ x ∂μ, Continuous (fun t => g t x))
    (hd : ∀ᵐ x ∂μ, ∀ t, HasDerivAt (fun t => f t x) (g t x) t)
    (a : ℝ) : HasDerivAt F (G a) a :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt J hJ ordConnected_univ hG.continuousOn
    (fun t _ => hf t) (fun t _ => hg t)
    (hc.mono fun _ h => h.continuousOn) (hd.mono fun _ h t _ => h t) (mem_univ _))

end WeightedSobolev.Pointwise

end

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob

section

variable {v w : Weight}

theorem angularFrequency_pow_le (ξ : R3) (k : ℕ) :
    angularFrequency ξ ^ k ≤ Weight.polynomial k ξ := by
  rw [polynomial_eq]
  exact pow_le_pow_left₀ (angularFrequency_nn _)
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)) _

theorem weight_angularFrequency_pow {k : ℕ} (h : v.up k ≤ w)
    (ξ : R3) : v ξ * angularFrequency ξ ^ k ≤ w ξ := by
  refine le_trans ?_ (Weight.le_def.mp h ξ)
  rw [Weight.up_apply, mul_comm]
  exact mul_le_mul_of_nonneg_right (angularFrequency_pow_le ..) (v.pos ξ).le

theorem weight_angularFrequency (h : v.up 1 ≤ w) (ξ : R3) : v ξ * angularFrequency ξ ≤ w ξ := by
  simpa only [pow_one] using weight_angularFrequency_pow h ξ

theorem up_one_sq (w : Weight) (ξ : R3) :
    (w.up 1 ξ) ^ 2 = (1 + angularFrequency ξ ^ 2) * (w ξ) ^ 2 := by
  rw [Weight.up_apply, polynomial_eq, pow_one, mul_pow, Real.sq_sqrt (by positivity)]

/-- Weighted estimate for a scalar multiplier. -/
structure SBound (w v : Weight) (m : R3 → ℝ) (C : ℝ) : Prop where
  meas : AEStronglyMeasurable m volume
  le (ξ) : v ξ * |m ξ| ≤ C * w ξ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SBound
variable {m : R3 → ℝ} {C : ℝ}

theorem has (h : SBound w v m C) {f : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ) :
    HasHartleyTransform (scalar v m f) (fun ξ => m ξ • φ ξ) :=
  hf.scalar h.meas (Eventually.of_forall h.le)

theorem norm (h : SBound w v m C) (f : HartleySpace w E) : ‖scalar v m f‖ ≤ C * ‖f‖ :=
  (h.has f.hasHart).norm_le f.hasHart fun ξ => by
    rw [norm_smul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.le ξ) (norm_nonneg _)

theorem norm_le (h : SBound w v m 1) (f : HartleySpace w E) : ‖scalar v m f‖ ≤ ‖f‖ :=
  (h.norm f).trans_eq (one_mul _)

theorem smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] (h : SBound w v m C)
    (c : 𝕜) (f : HartleySpace w E) : scalar v m (c • f) = c • scalar v m f :=
  (h.has (f.hasHart.smul c)).eq ((h.has f.hasHart).smul c) fun _ => smul_comm ..

end SBound

/-! ## Derivative symbols -/

namespace Derivative

/-- Minus angular frequency (component). -/
def q (i : Fin 3) (ξ : R3) := -(2 * π) * ξ i
def lapSym (ξ : R3) := -(angularFrequency ξ ^ 2)

theorem q_neg (i) (ξ) : q i (-ξ) = -q i ξ := by simp [q]

theorem q_le (i) (ξ) : |q i ξ| ≤ angularFrequency ξ := by
  have hp : 0 ≤ 2 * π := by positivity
  rw [q, abs_mul, abs_neg, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) hp

theorem q_sq (ξ : R3) : ∑ i, (q i ξ) ^ 2 = angularFrequency ξ ^ 2 := by
  simp only [q, angularFrequency, mul_pow, neg_sq, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]

theorem partialDeriv_bound (h : v.up 1 ≤ w) (i) : SBound w v (q i) 1 := by
  refine ⟨Continuous.aestronglyMeasurable (by unfold q; fun_prop), fun ξ => ?_⟩
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (q_le ..) (v.pos ξ).le).trans (weight_angularFrequency h ξ)

theorem coordLaplacian_bound (h : v.up 2 ≤ w) : SBound w v lapSym 1 := by
  refine ⟨(continuous_angularFrequency.pow 2).neg.aestronglyMeasurable, fun ξ => ?_⟩
  rw [one_mul, lapSym, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact weight_angularFrequency_pow h ξ

/-- Action of ∂ᵢ in frequency space, including reflection. -/
def symbol (i : Fin 3) (φ : R3 → E) (ξ : R3) := q i ξ • φ (-ξ)

end Derivative

section
open Derivative

namespace HasHartleyTransform
variable {f : HartleySpace w E} {φ : R3 → E}

theorem partialDeriv (hf : HasHartleyTransform f φ) (h : v.up 1 ≤ w) (i : Fin 3) :
    HasHartleyTransform (HartleySpace.partialDeriv v i f) (fun ξ => (-(2 * π) * ξ i) • φ (-ξ)) :=
  (partialDeriv_bound h i).has hf.reflect

theorem coordLaplacian (hf : HasHartleyTransform f φ) (h : v.up 2 ≤ w) :
    HasHartleyTransform (HartleySpace.coordLaplacian v f) (fun ξ => (-((2 * π * ‖ξ‖) ^ 2)) • φ ξ) :=
  (coordLaplacian_bound h).has hf

end HasHartleyTransform

theorem norm_partialDeriv_le (h : v.up 1 ≤ w) (i : Fin 3)
    (f : HartleySpace w E) : ‖HartleySpace.partialDeriv v i f‖ ≤ ‖f‖ :=
  ((partialDeriv_bound h i).norm_le (reflect f)).trans_eq f.norm_reflect

theorem norm_coordLaplacian_le (h : v.up 2 ≤ w)
    (f : HartleySpace w E) : ‖HartleySpace.coordLaplacian v f‖ ≤ ‖f‖ :=
  (coordLaplacian_bound h).norm_le f

end

namespace Derivative

/-! ## Norm identity -/

/-- Mass density for squared Sobolev norm. -/
def mass (w : Weight) (φ : R3 → E) (ξ : R3) : ℝ := ‖w ξ • φ ξ‖ ^ 2

theorem mass_symbol (w : Weight) (i) (φ : R3 → E) (ξ) :
    mass w (symbol i φ) (-ξ) = (q i ξ) ^ 2 * mass w φ ξ := by
  rw [mass, symbol, q_neg, neg_neg, w.neg, smul_comm (w ξ), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, neg_sq]
  rfl

theorem mass_up (w : Weight) (φ : R3 → E) :
    mass (w.up 1) φ = fun ξ => mass w φ ξ + ∑ i, mass w (symbol i φ) (-ξ) := by
  funext ξ
  simp only [mass_symbol, ← Finset.sum_mul, q_sq]
  rw [mass, mass, norm_weight, norm_weight, mul_pow, mul_pow, up_one_sq, mul_assoc,
    add_mul, one_mul]

theorem mass_int {f : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ) : Integrable (mass w φ) :=
  hf.memLp.norm.integrable_sq

theorem norm_mass {f : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ) :
    ‖f‖ ^ 2 = ∫ ξ, mass w φ ξ := by
  rw [hf.norm_eq]
  exact eLpNorm_toReal_pow 2 (by decide) hf.memLp

theorem upgrade {f : HartleySpace w E} {g : Fin 3 → HartleySpace w E}
    (hg : ∀ i, HasHartleyTransform (g i) (symbol i f.hartleyTransform)) :
    MemLp (fun ξ => w.up 1 ξ • f.hartleyTransform ξ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    ((w.up 1).continuous.aestronglyMeasurable.smul
      (Lp.memLp f.hartleyTransform).aestronglyMeasurable)).mpr ?_
  change Integrable (mass _ _)
  rw [mass_up]
  exact (mass_int f.hasHart).add
    (integrable_finsetSum _ fun i _ => (mass_int (hg i)).comp_neg)

end Derivative

open Derivative in
/-- Norm interpretation of increasing Sobolev order by one. -/
theorem norm_up_sq (w : Weight) (f : HartleySpace (w.up 1) E) :
    ‖f‖ ^ 2 = ‖toWeight w f‖ ^ 2 + ∑ i, ‖HartleySpace.partialDeriv w i f‖ ^ 2 := by
  have hf := f.hasHart.toWeight (w.le_up 1)
  have hg (i) : HasHartleyTransform (HartleySpace.partialDeriv w i f)
    (symbol i f.hartleyTransform) := f.hasHart.partialDeriv le_rfl i
  have hi (i) : Integrable (fun ξ => mass w (symbol i f.hartleyTransform) (-ξ)) :=
    (mass_int (hg i)).comp_neg
  rw [norm_mass f.hasHart, mass_up, integral_add (mass_int hf)
    (integrable_finsetSum _ fun i _ => hi i), ← norm_mass hf,
    integral_finsetSum _ (fun i _ => hi i)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    (integral_neg_eq_self _ volume).trans (norm_mass (hg i)).symm)

/-! ## Translation derivative -/

variable [FiniteDimensional ℝ E]

theorem HasRepresentative.mem_of_weighted {f : HartleySpace w E} {φ} (hf : HasRepresentative f φ)
    (hm : MemLp (fun ξ => v ξ • f.hartleyTransform ξ) 2 volume) :
    MemSob v φ := by
  obtain ⟨g, hg⟩ := (exists_toL2_iff (w := v) f.toL2).mpr (by rwa [hartley_toL2])
  exact ⟨g, HasRepresentative.of_toL2 (by rw [hg]; exact hf.toLp)⟩

namespace Derivative
variable (i : Fin 3)

def path (t : ℝ) : R3 := t • unitVec i

@[simp] theorem path_zero : path i 0 = 0 := zero_smul ..

theorem path_cont : Continuous (path i) := continuous_id.smul continuous_const

theorem phase (ξ : R3) (t : ℝ) :
    2 * π * ⟪ξ, path i t⟫ = -q i ξ * t := by
  have h : ⟪ξ, unitVec i⟫ = ξ i := by simp [unitVec, EuclideanSpace.inner_single_right]
  rw [path, real_inner_smul_right, h, q, neg_mul _ (ξ i), neg_neg, mul_comm t, mul_assoc (2 * π)]

theorem phase_deriv (ξ : R3) (t : ℝ) :
    HasDerivAt (fun s => 2 * π * ⟪ξ, path i s⟫) (-q i ξ) t := by
  simp only [phase]
  simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-q i ξ)

omit [FiniteDimensional ℝ E] in
theorem hart_deriv (φ : R3 → E) (ξ : R3) (t : ℝ) :
    HasDerivAt (fun s => hartTranslate (path i s) φ ξ)
      (hartTranslate (path i t) (symbol i φ) ξ) t := by
  have h := phase_deriv i ξ t
  have hd := (h.cos.smul_const (φ ξ)).sub (h.sin.smul_const (φ (-ξ)))
  rw [neg_mul_neg, mul_neg, neg_smul, sub_neg_eq_add] at hd
  rw [hartTranslate, symbol, symbol, q_neg, neg_neg, smul_smul, smul_smul,
    mul_neg, neg_smul, sub_neg_eq_add, add_comm]
  exact hd

def curve (f : HartleySpace w E) (t : ℝ) := translate (path i t) f

theorem curve_cont (f : HartleySpace w E) : Continuous (curve i f) := by
  unfold curve
  have h := (continuous_translate (E := E) (w := w)).comp
    ((path_cont i).prodMk (continuous_const (y := f)))
  exact h

@[simp] theorem curve_zero (f : HartleySpace w E) : curve i f 0 = f :=
  (f.hasPhys.translate (path i 0)).eq f.hasPhys fun _ => by rw [path_zero, add_zero]

/-- Differentiation as the generator of translations. -/
def Pair (f g : HartleySpace w E) : Prop :=
  ∀ t, HasDerivAt (curve i f) (curve i g t) t

theorem pair_of_hart {f g : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ)
    (hg : HasHartleyTransform g (symbol i φ)) :
    Pair i f g :=
  Pointwise.hasDerivAt hartleyTransform hartleyTransform_injective (curve_cont i g)
    (fun t => (hf.translate (path i t)).ae) (fun t => (hg.translate (path i t)).ae)
    (Eventually.of_forall fun ξ => continuous_iff_continuousAt.mpr
      fun t => (hart_deriv i _ ξ t).continuousAt)
    (Eventually.of_forall (hart_deriv i φ))

theorem pair_hartleyTransform {f g : HartleySpace w E} (h : Pair i f g) :
    HasHartleyTransform g (symbol i f.hartleyTransform) := by
  have hd := h 0
  rw [curve_zero] at hd
  refine Pointwise.ae_deriv hartleyTransform hd (fun t => (f.hasHart.translate (path i t)).ae)
    (Eventually.of_forall fun ξ => ?_)
  have e : hartTranslate (path i 0)
    (symbol i f.hartleyTransform) ξ = symbol i f.hartleyTransform ξ := by
    simp [hartTranslate]
  rw [← e]
  exact hart_deriv i _ _ _

theorem partialDeriv_pair (h : v.up 1 ≤ w) (f : HartleySpace w E) :
    Pair i (toWeight v f) (HartleySpace.partialDeriv v i f) :=
  pair_of_hart i (f.hasHart.toWeight ((v.le_up 1).trans h)) (f.hasHart.partialDeriv h i)

omit [FiniteDimensional ℝ E] in
theorem physical_deriv {φ : R3 → E} (hc : ContDiff ℝ 1 φ) (x : R3) (t : ℝ) :
    HasDerivAt (fun s => φ (x + path i s)) (VectorCalculus.partialDeriv i φ (x + path i t)) t := by
  have h : HasDerivAt (path i) (unitVec i) t := by
    unfold path
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const (unitVec i : R3)
  exact (hc.differentiable one_ne_zero (x + path i t)).hasFDerivAt.comp_hasDerivAt t (h.const_add x)

omit [FiniteDimensional ℝ E] in
theorem partialDeriv_cont {φ : R3 → E} (hc : ContDiff ℝ 1 φ) :
    Continuous (VectorCalculus.partialDeriv i φ) :=
  (contDiff_partialDeriv hc i (m := 0) (by simp)).continuous

theorem pair_of_phys {f g : HartleySpace w E} {φ}
    (hf : HasRepresentative f φ) (hc : ContDiff ℝ 1 φ)
    (hg : HasRepresentative g (VectorCalculus.partialDeriv i φ)) :
    Pair i f g :=
  Pointwise.hasDerivAt toL2 toL2_injective (curve_cont i g)
    (fun t => (hf.translate (path i t)).toLp) (fun t => (hg.translate (path i t)).toLp)
    (Eventually.of_forall fun _ => (partialDeriv_cont i hc).comp (continuous_const.add (path_cont i)))
    (Eventually.of_forall (physical_deriv i hc))

theorem pair_phys {f g : HartleySpace w E} {φ} (h : Pair i f g)
    (hf : HasRepresentative f φ) (hc : ContDiff ℝ 1 φ) :
    (g : R3 → E) = VectorCalculus.partialDeriv i φ := by
  have hd := h 0
  rw [curve_zero] at hd
  refine HasRepresentative.coe_eq (HasRepresentative.of_toL2 (Pointwise.ae_deriv toL2 hd
    (fun t => (hf.translate (path i t)).toLp) (Eventually.of_forall fun x => ?_)))
      (partialDeriv_cont i hc)
  simpa only [path_zero, add_zero] using physical_deriv i hc x 0

theorem coe_partialDeriv (h : v.up 1 ≤ w) {f : HartleySpace w E} {φ}
    (hf : HasRepresentative f φ) (hc : ContDiff ℝ 1 φ) :
    (HartleySpace.partialDeriv v i f : R3 → E) = VectorCalculus.partialDeriv i φ :=
  pair_phys i (partialDeriv_pair i h f) (hf.toWeight ((v.le_up _).trans h)) hc

end Derivative

open Derivative in
/-- First derivatives test the increment in regularity. -/
theorem memSob_up {φ : R3 → E} (hc : ContDiff ℝ 1 φ) (v : Weight) :
    MemSob (v.up 1) φ ↔ MemSob v φ ∧ ∀ i, MemSob v (VectorCalculus.partialDeriv i φ) := by
  constructor
  · rintro ⟨f, (hf : HasRepresentative f φ)⟩
    exact ⟨⟨_, hf.toWeight (v.le_up 1)⟩,
      fun i => ⟨_, EventuallyEq.of_eq (coe_partialDeriv i le_rfl hf hc)⟩⟩
  · rintro ⟨⟨f, (hf : HasRepresentative f φ)⟩, hg⟩
    choose g hg using hg
    have hm := upgrade (g := g) (fun i => pair_hartleyTransform i (pair_of_phys i hf hc (hg i)))
    exact hf.mem_of_weighted hm

omit [FiniteDimensional ℝ E] in
theorem HasRepresentative.sum {ι : Type*} {s : Finset ι} {f : ι → HartleySpace w E} {φ : ι → R3 → E}
    (hf : ∀ i ∈ s, HasRepresentative (f i) (φ i)) :
    HasRepresentative (∑ i ∈ s, f i) (fun x => ∑ i ∈ s, φ i x) :=
  HasRepresentative.of_toL2 (Pointwise.ae_sum HartleySpace.toL2 s (F := f)
    (f := φ) (fun i hi => (hf i hi).toLp))

theorem HasRepresentative.partialDeriv (h : v.up 1 ≤ w) (i) {f : HartleySpace w E} {φ}
    (hf : HasRepresentative f φ) (hc : ContDiff ℝ 1 φ) :
    HasRepresentative (HartleySpace.partialDeriv v i f) (VectorCalculus.partialDeriv i φ) :=
  EventuallyEq.of_eq (Derivative.coe_partialDeriv i h hf hc)

namespace Derivative

omit [FiniteDimensional ℝ E] in
theorem symbol_sq (φ : R3 → E) (i) (ξ) :
    symbol i (symbol i φ) ξ = (-((q i ξ) ^ 2)) • φ ξ := by
  rw [symbol, symbol, q_neg, neg_neg, smul_smul, mul_neg, sq]

omit [FiniteDimensional ℝ E] in
theorem coordLaplacian_eq (h : v.up 2 ≤ w) (f : HartleySpace w E) :
    HartleySpace.coordLaplacian v f = ∑ i, HartleySpace.partialDeriv v i
      (HartleySpace.partialDeriv (v.up 1) i f) := by
  have h' : (v.up 1).up 1 ≤ w := h
  refine (f.hasHart.coordLaplacian h).eq (HasHartleyTransform.sum
    (fun i _ => show HasHartleyTransform _ (symbol i (symbol i f.hartleyTransform)) from
      (f.hasHart.partialDeriv h' i).partialDeriv le_rfl i)) fun ξ => ?_
  simp only [symbol_sq, ← Finset.sum_smul, Finset.sum_neg_distrib, q_sq]
  rfl

theorem coe_coordLaplacian (h : v.up 2 ≤ w) {f : HartleySpace w E} {φ}
    (hf : HasRepresentative f φ) (hc : ContDiff ℝ 2 φ) :
    (HartleySpace.coordLaplacian v f : R3 → E) = VectorCalculus.coordLaplacian φ := by
  have h' : (v.up 1).up 1 ≤ w := h
  have h1 : ContDiff ℝ 1 φ := hc.of_le (by decide)
  have hp (i) : ContDiff ℝ 1 (VectorCalculus.partialDeriv i φ) := contDiff_partialDeriv hc i le_rfl
  rw [coordLaplacian_eq h]
  exact (HasRepresentative.sum
    (fun i _ => (hf.partialDeriv h' i h1).partialDeriv le_rfl i (hp i))).coe_eq
    (continuous_finsetSum _ (fun i _ => partialDeriv_cont i (hp i)))

end Derivative

theorem partialDeriv_apply (h : v.up 1 ≤ w) (i : Fin 3) {f : HartleySpace w E}
    (hc : ContDiff ℝ 1 f) (x : R3) :
      HartleySpace.partialDeriv v i f x = VectorCalculus.partialDeriv i f x :=
  congrFun (Derivative.coe_partialDeriv i h f.hasPhys hc) x

theorem coordLaplacian_apply (h : v.up 2 ≤ w) {f : HartleySpace w E}
    (hc : ContDiff ℝ 2 f) (x : R3) :
      HartleySpace.coordLaplacian v f x = VectorCalculus.coordLaplacian f x :=
  congrFun (Derivative.coe_coordLaplacian h f.hasPhys hc) x

/-! ## Higher differentiability

At order `k`, translations are C^k as curves in L² (on the Hartley side),
by iterating the translation derivative above. Now the field with
Hartley transform `1 / polynomial (k+2)` has order `k`. Its translates give
reproducing kernels, so joint evaluation at order `k+2` is C^k.
-/

namespace Regularity

open Derivative

theorem translate_add (f : HartleySpace w E) (x y : R3) :
    translate (x + y) f = translate x (translate y f) :=
  (f.hasPhys.translate _).eq ((f.hasPhys.translate _).translate _)
    fun _ => by rw [add_assoc]

theorem pair_translate {i} {f g : HartleySpace w E} (h : Pair i f g) (x : R3) (t : ℝ) :
    HasDerivAt (fun s => translate (x + path i s) f) (translate (x + path i t) g) t := by
  simp only [translate_add]
  exact (translate x).hasFDerivAt.comp_hasDerivAt t (h t)

/-- Translations measured in L² of frequency. -/
def orbit (f : HartleySpace w E) (x : R3) := (translate x f).hartleyTransform

theorem orbit_cont (f : HartleySpace w E) : Continuous (orbit f) := by
  have h := (continuous_translate (w := w)).comp
    (continuous_id.prodMk (continuous_const (y := f)))
  exact hartleyTransform.continuous.comp h

theorem orbit_weight (h : v ≤ w) (f : HartleySpace w E) :
    orbit (toWeight v f) = orbit f :=
  funext fun x => Lp.ext (((f.hasHart.toWeight h).translate x).ae.trans
    (f.hasHart.translate x).ae.symm)

theorem orbit_deriv (v : Weight) (f : HartleySpace (v.up 1) E) (i) (x : R3) (t : ℝ) :
    HasDerivAt (fun s => orbit f (x + path i s))
      (orbit (HartleySpace.partialDeriv v i f) (x + path i t)) t := by
  rw [← orbit_weight (v.le_up 1) f]
  exact hartleyTransform.hasFDerivAt.comp_hasDerivAt t
    (pair_translate (partialDeriv_pair i le_rfl f) x t)

/-- Generates reproducing kernels by translation. -/
def seed (k : ℕ) : Sobolev k ℝ := ofHart _ fun ξ => (Weight.polynomial (k + 2) ξ)⁻¹

theorem hart_seed (k : ℕ) :
    HasHartleyTransform (seed k) (fun ξ => (Weight.polynomial (k + 2) ξ)⁻¹) :=
  HasHartleyTransform.ofHart (mem_inv_polynomial.ae_eq (Eventually.of_forall fun ξ => by
    dsimp only
    rw [smul_eq_mul, ← Weight.polynomial_up, Weight.up_apply,
      mul_inv_rev, mul_inv_cancel_left₀ (Weight.pos (Weight.polynomial k) ξ).ne']))

theorem kernel (k : ℕ) (x : R3) :
    (orbit (seed k) (-x) : R3 → ℝ) =ᵐ[volume] fun ξ => cas x ξ * (Weight.polynomial (k + 2) ξ)⁻¹ := by
  refine ((hart_seed k).translate (-x)).ae.trans (Eventually.of_forall fun ξ => ?_)
  rw [hartTranslate, Weight.neg, inner_neg_right, mul_neg, Real.cos_neg, Real.sin_neg,
    neg_smul, sub_neg_eq_add, ← add_smul, smul_eq_mul, real_inner_comm]
  rfl

def pairing : SpatialL2 ℝ →L[ℝ] SpatialL2 E →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume 2 2

theorem reproduce {k} (f : Sobolev (k + 2) E) (x : R3) :
    pairing (orbit (seed k) (-x)) f.coeff = f x := by
  rw [pairing, ContinuousLinearMap.lpPairing_eq_integral]
  refine Eq.trans ?_ (congrFun (integral_eq (integrable_hartleyTransform (Nat.le_add_left ..) f)) x)
  refine integral_congr_ae ?_
  filter_upwards [kernel k x, f.coeff_ae] with ξ h e
  rw [ContinuousLinearMap.lsmul_apply, h, e, smul_smul,
    inv_mul_cancel_right₀ (Weight.pos _ ξ).ne']

/-! Elementary calculus: continuous partials imply differentiability. -/
section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {d : ℕ} {f : V d → X} {g : Fin d → V d → X}

open Set in
/-- Update a derivative when perturbing the input along a line: use the
partial chain rule (joint continuity of the directional derivative). -/
private theorem increment {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : Y) (L : Y →L[ℝ] ℝ) {f g : Y → X}
    (hf : Continuous f) (hc : Continuous g)
    (hd : ∀ y t, HasDerivAt (fun s : ℝ => f (y + s • v)) (g (y + t • v)) t)
    {p : Y → Y} (hp : Continuous p)
    {D : Y →L[ℝ] X} (h : HasFDerivAt (fun x => f (p x)) D 0) :
    HasFDerivAt (fun x => f (p x + L x • v)) (D + L.smulRight (g (p 0))) 0 := by
  let F (y : Y) (t : ℝ) := f (y + t • v)
  let A := (ContinuousLinearMap.smulRightL ℝ ℝ X) (.id ℝ ℝ)
  have he y t : fderiv ℝ (F y) t = A (g (y + t • v)) :=
    (hd y t).hasFDerivAt.fderiv
  have cx : SpatialContDiffOn 1 F (univ ×ˢ univ) := by
    rw [← zero_add 1, cxOn_succ_iff (by simp) (by simp), cxOn_zero_iff (by simp)]
    simp only [he]
    exact ⟨(by unfold F; fun_prop), fun y t _ => (hd y t).differentiableAt, by fun_prop⟩
  have hj := cx.hasFDeriv_comp_iff (p := p) (a := 0) (J := univ) (mem_univ _) univ_mem
    (by simpa only [nhdsWithin_univ] using hp.tendsto 0)
    L.hasFDerivAt.hasFDerivWithinAt D

  rw [he] at hj
  simp only [hasFDerivWithinAt_univ, F, map_zero, zero_smul, add_zero] at hj
  exact hj.mpr h

/-- Higher regularity from partial derivatives, via induction on the set
of coordinates included in the derivative test. -/
theorem succ_of_partials (k : ℕ) (hf : Continuous f) (hc : ∀ i, ContDiff ℝ k (g i))
    (hd : ∀ i z t, HasDerivAt (fun s : ℝ => f (z + s • unitVec i)) (g i (z + t • unitVec i)) t) :
    ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by
  let L (i : Fin d) : X →L[ℝ] V d →L[ℝ] X :=
    ContinuousLinearMap.smulRightL ℝ (V d) X (EuclideanSpace.proj i)
  refine contDiff_succ_iff_hasFDerivAt.mpr ⟨fun x => ∑ i, L i (g i x),
    ContDiff.sum fun i _ => (L i).contDiff.comp (hc i), fun x => ?_⟩
  let p (s : Finset (Fin d)) (h : V d) := x + ∑ i ∈ s, h i • unitVec i
  suffices ∀ s, HasFDerivAt (fun h => f (p s h)) (∑ i ∈ s, L i (g i x)) 0 by
    simpa only [p, sum_unitVec, hasFDerivAt_comp_add_left, add_zero] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [p] using hasFDerivAt_const (f x) (0 : V d)
  | @insert i s hi ih =>
    have hp : Continuous (p s) := by unfold p; fun_prop
    have ht := increment _ (EuclideanSpace.proj i) hf (hc i).continuous (hd i) hp ih
    rw [show p s 0 = x by simp [p]] at ht
    have ins h : p (insert i s) h = p s h + h i • unitVec i := by
      unfold p
      rw [Finset.sum_insert hi, add_assoc, add_comm (h i • _)]
    simp only [ins]
    rw [Finset.sum_insert hi, add_comm]
    exact ht
end

theorem orbit_contDiff (k : ℕ) (f : Sobolev k E) : ContDiff ℝ k (orbit f) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact orbit_cont f
  | succ k ih =>
    rw [Nat.cast_succ]
    exact succ_of_partials k (orbit_cont f)
      (fun i => ih (HartleySpace.partialDeriv _ i f)) (orbit_deriv (.polynomial k) f)

end Regularity

open Regularity in
/-- Joint evaluation has `k` continuous derivatives when the weight
dominates order `k+2`. -/
theorem contDiff_eval_of_le {k : ℕ} (h : Weight.polynomial (k + 2) ≤ w) :
    ContDiff ℝ k (fun p : HartleySpace w E × R3 => p.1 p.2) := by
  let T : HartleySpace w E →L[ℝ] SpatialL2 E :=
    (coeffLIE ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L toWeight (.polynomial (k + 2))
  have hf : ContDiff ℝ k (fun p : HartleySpace w E × R3 => T p.1) :=
    T.contDiff.comp contDiff_fst
  have hs : ContDiff ℝ k (fun p : HartleySpace w E × R3 => -p.2) := contDiff_snd.neg
  have hc := ((pairing (E := E)).contDiff.comp ((orbit_contDiff k (seed k)).comp hs)).clm_apply hf
  change ContDiff ℝ k (fun p : HartleySpace w E × R3 =>
    pairing (orbit (seed k) (-p.2)) (toWeight (.polynomial (k + 2)) p.1).coeff) at hc
  simpa only [reproduce, coe_toWeight h] using hc

theorem contDiff_of_le {k : ℕ} (h : Weight.polynomial (k + 2) ≤ w)
    (f : HartleySpace w E) : ContDiff ℝ k f := by
  have hc : ContDiff ℝ k (fun x : R3 => (f, x)) := contDiff_const.prodMk contDiff_id
  have h' := (contDiff_eval_of_le (E := E) h).comp hc
  exact h'

theorem contDiff_eval {k : ℕ} (h : k + 2 ≤ w.order) :
    ContDiff ℝ k (fun p : HartleySpace w E × R3 => p.1 p.2) :=
  contDiff_eval_of_le (Weight.polynomial_le h)

theorem contDiff {k : ℕ} (h : k + 2 ≤ w.order) (f : HartleySpace w E) : ContDiff ℝ k f :=
  contDiff_of_le (Weight.polynomial_le h) f

end

/-! ## Shifting inner products -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v w : Weight}

private theorem shift_point (v : Weight) (ξ : R3) (x y : E) :
    (v ξ) ^ 2 * ⟪x, y - (-((2 * π * ‖ξ‖) ^ 2)) • y⟫ =
      (v.up 1 ξ) ^ 2 * ⟪x, y⟫ := by
  rw [inner_sub_right, real_inner_smul_right, up_one_sq, angularFrequency, neg_mul, sub_neg_eq_add,
    ← one_add_mul, ← mul_assoc, mul_comm ((v ξ) ^ 2)]

/-- Move one Bessel weight increment from one factor to the other. -/
theorem inner_shift
    (h : v.up 2 ≤ w) (f g : HartleySpace w E) :
    ⟪toWeight v f, toWeight v g - HartleySpace.coordLaplacian v g⟫ =
      ⟪toWeight (v.up 1) f, toWeight (v.up 1) g⟫ := by
  have h' : v.up 1 ≤ w := (Weight.up_mono (by decide) le_rfl).trans h
  have h'' := (v.le_up 2).trans h
  rw [(f.hasHart.toWeight h'').inner
    ((g.hasHart.toWeight h'').sub (g.hasHart.coordLaplacian h)),
    (f.hasHart.toWeight h').inner (g.hasHart.toWeight h')]
  exact integral_congr_ae (.of_forall fun ξ => shift_point v ξ _ _)

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
