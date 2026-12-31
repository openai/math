module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import OAI.Analysis.VectorCalculus.Identities
public import OAI.Analysis.VectorCalculus.Complex
public import OAI.Analysis.HeatKernel.Action


open OAI.Analysis.VectorCalculus

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal Real

namespace HeatKernel

section
variable {A E F : Type*} [MeasurableSpace A] {μ : Measure A}
  [TopologicalSpace E] [NormedAddCommGroup F] {f : A → E → F} {S : Set E}

lemma DominatedOn.pullAlong (hf : DominatedOn f μ S)
    {E' : Type*} [TopologicalSpace E'] {S' : Set E'} {g : E' → E}
    (hg : ContinuousOn g S') (hm : MapsTo g S' S) :
    DominatedOn (fun a x => f a (g x)) μ S' := by
  refine ⟨fun _ hx => hf.meas _ (hm hx), ?_⟩
  intro x hx
  obtain ⟨_, hU, _, hi, hb⟩ := hf.bound _ (hm hx)
  exact ⟨_, (hg x hx).tendsto_nhdsWithin hm hU, _, hi, hb.mono fun _ h _ hy => h _ hy⟩

end

open RCLike (re)
open scoped FastNormed FastVector

namespace KernelOperators

section

variable {𝕜 : Type} [RCLike 𝕜] {z : 𝕜}

/-- In dimension three the tail is absolutely convergent. -/
def potential (z : 𝕜) (x : R3) : 𝕜 :=
  ∫ s : ℝ in Ioi 0, gaussianKernel (z + s) x

private def decay (n r s : ℝ) : ℝ := (r ^ 2 + s) ^ (-n / 2)

variable {r n A : ℝ}

private theorem integral_decay (hn : 2 < n) (hr : 0 < r) :
    ∫ s in Ioi 0, decay n r s = 2 / (n - 2) / r ^ (n - 2) := by
  have h := (measurePreserving_add_left volume (r ^ 2)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft _).measurableEmbedding (· ^ (-n / 2)) (Ioi (r ^ 2))
  rw [show (r ^ 2 + ·) ⁻¹' Ioi (r ^ 2) = Ioi 0 by ext; simp,
    integral_Ioi_rpow_of_lt (by linarith) (by positivity),
    ← Real.rpow_natCast_mul hr.le,
    show (↑(2 : ℕ) : ℝ) * (-n / 2 + 1) = -(n - 2) by push_cast; ring, Real.rpow_neg hr.le] at h
  refine h.trans ?_
  rw [show -n / 2 + 1 = -(n - 2) / 2 by ring, div_div_eq_mul_div, div_neg]
  ring

private theorem integrable_decay (hn : 2 < n) (hr : 0 < r) :
    Integrable (decay n r) (volume.restrict (Ioi 0)) := by
  by_contra h
  have he := integral_decay hn hr
  rw [integral_undef h] at he
  have hn' := sub_pos.mpr hn
  exact (by positivity : 0 < 2 / (n - 2) / r ^ (n - 2)).ne he

theorem re_add_pos (hz : 0 < re z) {s : ℝ} (hs : 0 ≤ s) :
    0 < re (z + s) := by
  rw [map_add, RCLike.ofReal_re]
  exact add_pos_of_pos_of_nonneg hz hs

private theorem decay_sq {t s R : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hR : 0 ≤ R) (hr : 0 < r) (hr' : r ≤ √t + R) (hn : 0 ≤ n) :
    ((√(t + s) + R) ^ n)⁻¹ ≤ decay n r s := by
  have h : r ^ 2 + s ≤ (√(t + s) + R) ^ 2 := by
    refine (add_le_add (pow_le_pow_left₀ hr.le hr' 2) le_rfl).trans ?_
    rw [add_sq, add_sq, Real.sq_sqrt ht.le, Real.sq_sqrt (by positivity)]
    have h' := Real.sqrt_le_sqrt (show t ≤ t + s by simpa)
    linarith only [mul_le_mul_of_nonneg_right h' hR]
  have h' := Real.rpow_le_rpow_of_nonpos (by positivity) h (show -n / 2 ≤ 0 by linarith)
  rw [← Real.rpow_natCast_mul (by positivity),
    show (↑(2 : ℕ) : ℝ) * (-n / 2) = -n by push_cast; ring,
    Real.rpow_neg (by positivity)] at h'
  exact h'

private theorem bound (is : List (Fin 3)) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A → ∀ x : R3, ∀ {r : ℝ},
    0 < r → r ≤ √(re z) + ‖x‖ → ∀ {s : ℝ}, 0 ≤ s →
      ‖iteratedPartialDeriv is (gaussianKernel (z + s)) x‖ ≤ C * decay (3 + is.length) r s := by
  obtain ⟨C, hC, h⟩ := envelope_gaussianKernel (𝕜 := 𝕜) is (max 1 A) (↑(3 : ℕ) + is.length)
  refine ⟨C, hC, fun {z} hz hz' x {r} hr hr' {s} hs => ?_⟩
  have hp := re_add_pos hz hs
  have he := (h hp (sector_add (sector_mono (le_max_right ..) hz')
    (sector_mono (le_max_left ..) (sector_ofReal hs)))).bound x
  rw [critical_factor hp, map_add, RCLike.ofReal_re, div_eq_mul_inv] at he
  push_cast at he
  exact he.trans (mul_le_mul_of_nonneg_left (decay_sq hz hs (norm_nonneg _)
    hr hr' (by positivity)) hC.le)

private theorem exp_gt (is : List (Fin 3)) : 2 < (3 : ℝ) + is.length :=
  lt_add_of_lt_of_nonneg (by norm_num) (by positivity)

private theorem hasDerivAt_s (is : List (Fin 3)) (hz : 0 < re z)
    (x : R3) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun u : ℝ => iteratedPartialDeriv is (gaussianKernel (z + u)) x)
      (coordLaplacian (iteratedPartialDeriv is (gaussianKernel (z + s))) x) s := by
  have hd : HasDerivAt (fun u : ℝ => z + u) 1 s := by
    refine HasDerivAt.const_add z ?_
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt (x := s) |>.hasDerivAt
  exact ((hasDerivAt_iteratedPartialDeriv_gaussianKernel is
    (re_add_pos hz hs) x).scomp s hd).congr_deriv (one_smul ..)

private theorem dom (is : List (Fin 3)) :
    DominatedOn (fun (s : ℝ) (v : 𝕜 × R3) => iteratedPartialDeriv is (gaussianKernel (v.1 + s)) v.2)
      (volume.restrict (Ioi 0)) {v | 0 < re v.1} where
  meas v hv := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact fun _ hs => (hasDerivAt_s is hv v.2 (le_of_lt hs)).continuousAt.continuousWithinAt
  bound v hv := by
    change 0 < re v.1 at hv
    obtain ⟨A, -, hA⟩ := eventually_sector hv
    obtain ⟨r, hr, hr'⟩ := exists_between (Real.sqrt_pos.mpr hv)
    have h : ∀ᶠ w in 𝓝 v.1, 0 < re w ∧ w ∈ heatSector A ∧ r < √(re w) :=
      (eventually_re_pos hv).and (hA.and
        (RCLike.continuous_re.sqrt.continuousAt.eventually (lt_mem_nhds hr')))
    obtain ⟨C, -, hb⟩ := bound (𝕜 := 𝕜) is A
    refine ⟨_, nhdsWithin_le_nhds (continuous_fst.continuousAt (x := v) |>.eventually h), _,
      (integrable_decay (exp_gt is) hr).const_mul C, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs u hu
    exact hb hu.1 hu.2.1 u.2 hr (le_add_of_le_of_nonneg hu.2.2.le (norm_nonneg _)) (le_of_lt hs)

private theorem smoothIntegrand (hz : 0 < re z) :
    SmoothIntegrand ∞ (fun s : ℝ => gaussianKernel (d := 3) (z + s))
      (volume.restrict (Ioi 0)) univ :=
  SmoothIntegrand.of_iteratedPartialDeriv le_rfl isOpen_univ
    (Eventually.of_forall fun _ _ _ => (contDiff_gaussianKernel _).contDiffAt)
    (fun is _ => DominatedOn.pullAlong (dom is) (g := (z, ·))
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => hz))

theorem integrable_tail (is : List (Fin 3)) (hz : 0 < re z) (x : R3) :
    Integrable (fun s : ℝ => iteratedPartialDeriv is (gaussianKernel (z + s)) x)
      (volume.restrict (Ioi 0)) :=
  (dom is).integrable (x := (z, x)) hz

theorem iteratedPartialDeriv_potential (is : List (Fin 3)) (hz : 0 < re z) (x : R3) :
    iteratedPartialDeriv is (potential z) x = ∫ s :
      ℝ in Ioi 0, iteratedPartialDeriv is (gaussianKernel (z + s)) x :=
  SmoothIntegrand.iteratedPartialDeriv_integral (smoothIntegrand hz) (mem_univ x) is (nat_le_infty _)

private theorem coordLaplacian_iteratedPartialDeriv_potential
    (is : List (Fin 3)) (hz : 0 < re z) (x : R3) :
    coordLaplacian (iteratedPartialDeriv is (potential z)) x = ∫ s :
      ℝ in Ioi 0, coordLaplacian (iteratedPartialDeriv is (gaussianKernel (z + s))) x := by
  unfold coordLaplacian
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => iteratedPartialDeriv_potential (i :: i :: is) hz x
  · exact fun i _ => integrable_tail (i :: i :: is) hz x

private theorem dom_coordLaplacian (is : List (Fin 3)) (x : R3) :
    DominatedOn (fun (s : ℝ) (w : 𝕜) => coordLaplacian
      (iteratedPartialDeriv is (gaussianKernel (w + s))) x)
      (volume.restrict (Ioi 0)) {w | 0 < re w} := by
  unfold coordLaplacian
  exact .sum _ (fun i _ => DominatedOn.pullAlong (dom (i :: i :: is)) (g := (·, x))
    (continuousOn_id.prodMk continuousOn_const) (fun _ h => h))

theorem coordLaplacian_potential (hz : 0 < re z) (x : R3) :
    coordLaplacian (potential z) x = -gaussianKernel z x := by
  have hd := (dom_coordLaplacian [] x).integrable hz
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun _ hs => hasDerivAt_s [] hz x (le_of_lt hs)) hd (integrable_tail [] hz x)
  refine (coordLaplacian_iteratedPartialDeriv_potential [] hz x).trans ?_
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ => hasDerivAt_s [] hz x) hd ht

private theorem deriv_iteratedPartialDeriv_potential (is : List (Fin 3)) (hz : 0 < re z) (x : R3) :
    HasDerivAt (fun w => iteratedPartialDeriv is (potential w) x)
      (coordLaplacian (iteratedPartialDeriv is (potential z)) x) z := by
  have hd := dom_coordLaplacian (𝕜 := 𝕜) is x
  obtain ⟨U, hU, B, hB, hb⟩ := hd.bound _ hz
  have he : {w | 0 < re w} ∈ 𝓝 z := eventually_re_pos hz
  rw [nhdsWithin_eq_nhds.mpr he] at hU
  rw [coordLaplacian_iteratedPartialDeriv_potential is hz]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : 𝕜) (s : ℝ) => iteratedPartialDeriv is (gaussianKernel (w + s)) x)
    (F' := fun (w : 𝕜) (s : ℝ) => coordLaplacian (iteratedPartialDeriv is (gaussianKernel (w + s))) x)
    (inter_mem hU he)
    ((eventually_re_pos hz).mono fun _ hw => (integrable_tail is hw x).1)
    (integrable_tail is hz x) (hd.meas z hz)
    (hb.mono fun _ h w hw => h w hw.1) hB ?_).2.congr_of_eventuallyEq
    ((eventually_re_pos hz).mono fun _ hw => iteratedPartialDeriv_potential is hw x)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
  exact (hasDerivAt_iteratedPartialDeriv_gaussianKernel is
    (re_add_pos hw.2 (le_of_lt hs)) x).comp_add_const w _

theorem profile_potential : Profile (-2) 1 (potential (𝕜 := 𝕜)) where
  smooth hz := contDiff_iff_contDiffAt.mpr (fun x =>
    (smoothIntegrand hz).contDiffAt (mem_univ x))
  deriv_iteratedPartialDeriv is _ hz := deriv_iteratedPartialDeriv_potential is hz
  envelope_iteratedPartialDeriv is A := by
    obtain ⟨C, hC, h⟩ := bound (𝕜 := 𝕜) is A
    have hn := exp_gt is
    refine ⟨C * (2 / (3 + is.length - 2)), ?_, fun {z} hz hz' => ⟨hz, ?_, fun x => ?_⟩⟩
    · have := sub_pos.mpr hn; positivity
    · have := sub_pos.mpr hn; positivity
    have hr : 0 < √(re z) + ‖x‖ := by positivity
    rw [iteratedPartialDeriv_potential is hz]
    refine (norm_integral_le_of_norm_le ((integrable_decay hn hr).const_mul C)
      ((ae_restrict_mem measurableSet_Ioi).mono
        fun _ hs => h hz hz' x hr le_rfl (le_of_lt hs))).trans_eq ?_
    rw [integral_const_mul, integral_decay hn hr, ← mul_div_assoc,
      show (↑(3 : ℕ) : ℝ) + (-2 + is.length) = 1 + is.length by push_cast; ring,
      critical_factor hz,
      show (3 : ℝ) + is.length - 2 = 1 + is.length by ring]

theorem potential_ofReal {t : ℝ} (ht : 0 < t) (x : R3) :
    potential (t : 𝕜) x = (potential t x : ℝ) := by
  unfold potential
  rw [← integral_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← RCLike.ofReal_add, gaussianKernel_ofReal (add_pos ht hs)]
  simp

/-! ## Stokes kernel calculus

The formula for `oseenCoefficient` is the sum of a Gaussian derivative with
third derivatives of the potential. As a result we can write the
projection term in `oseen` as a gradient. The divergence-free property
then follows from `coordLaplacian_potential`.
-/

theorem coeff_formula (hz : 0 < re z) (i j k : Fin 3) (x : R3) :
    oseenCoefficient i j k z x = (if i = j then partialDeriv k (gaussianKernel z) x else 0) +
      iteratedPartialDeriv [i, j, k] (potential z) x := by
  rw [oseenCoefficient, iteratedPartialDeriv_potential _ hz]

theorem profile_coeff (i j k : Fin 3) :
    Profile 1 4 (oseenCoefficient (𝕜 := 𝕜) i j k) := by
  have h1 : Profile 1 4 (fun z : 𝕜 => fun x : R3 =>
      if i = j then partialDeriv k (gaussianKernel z) x else 0) := by
    by_cases hij : i = j
    · have h := (profile_gaussianKernel (𝕜 := 𝕜) 3 3).diff [k]
      norm_num at h
      simp_rw [ite_eq_left hij]
      exact h
    · simp_rw [ite_eq_right hij]
      exact profile_zero
  have h := (profile_potential (𝕜 := 𝕜)).diff [i, j, k]
  norm_num at h
  exact (h1.add h).congr fun hz => funext fun x => (coeff_formula hz i j k x).symm

namespace FastOseen

abbrev Target (𝕜 : Type) [RCLike 𝕜] := Mat 3 3 𝕜 →L[𝕜] V 3 𝕜

fast_space 𝕜 (Target 𝕜)
cached_action high - 1 ℝ (Target 𝕜)

end FastOseen

open scoped FastOseen

private def basis (i j k : Fin 3) : (Mat 3 3 𝕜) →L[𝕜] V 3 𝕜 :=
  ((EuclideanSpace.proj j).comp
    (ContinuousLinearMap.apply 𝕜 _ (unitVec k))).smulRight (unitVec i)

private theorem basis_apply (i j k : Fin 3) (T : Mat 3 3 𝕜) :
    basis i j k T = mentry T j k • unitVec i := rfl

private theorem oseen_eq (z : 𝕜) (x : R3) :
    oseen z x = ∑ i, ∑ j, ∑ k, oseenCoefficient i j k z x • basis i j k := rfl

private theorem profile_sum3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (B : Fin 3 → Fin 3 → Fin 3 → E)
    (f : 𝕜 → R3 → E) (hf : ∀ z x, f z x =
      ∑ i, ∑ j, ∑ k, oseenCoefficient i j k z x • B i j k) :
    Profile 1 4 f := by
  rw [funext fun z => funext (hf z)]
  refine profile_sum _ fun i => profile_sum _ fun j => profile_sum _ fun k => ?_
  exact (profile_coeff i j k).clm ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (B i j k))

theorem profile_oseen : Profile 1 4 (oseen (𝕜 := 𝕜)) :=
  profile_sum3 basis oseen oseen_eq

theorem solution_oseen : IntegrableProfile 1 (oseen (𝕜 := 𝕜)) := by
  unfold IntegrableProfile
  norm_num
  exact profile_oseen

theorem oseen_apply (z : 𝕜) (x : R3) (T : Mat 3 3 𝕜) (i : Fin 3) :
    oseen z x T i = ∑ j, ∑ k, oseenCoefficient i j k z x * mentry T j k := by
  rw [oseen_eq]
  simp [basis_apply]

theorem coeff_ofReal {t : ℝ} (ht : 0 < t) (i j k : Fin 3) (x : R3) :
    oseenCoefficient i j k (t : 𝕜) x = (oseenCoefficient i j k t x : ℝ) := by
  have ht' : 0 < re (t : 𝕜) := by simpa
  rw [coeff_formula ht', coeff_formula (z := t) ht, RCLike.ofReal_add,
    funext (potential_ofReal ht), funext (gaussianKernel_ofReal ht)]
  refine congrArg₂ (· + ·) ?_ (iteratedPartialDeriv_clm _ (RCLike.ofRealCLM (K := 𝕜))
    (profile_potential.cd (z := t) ht _))
  split
  · exact iteratedPartialDeriv_clm [k] (RCLike.ofRealCLM (K := 𝕜))
      ((profile_gaussianKernel 3 0).cd (z := t) ht _)
  · rw [RCLike.ofReal_zero]

theorem oseen_ofReal {t : ℝ} (ht : 0 < t) (x : R3) (T : Mat 3 3) :
    oseen (t : 𝕜) x (ofRealMat 𝕜 T) = ofRealVec 𝕜 (oseen t x T) := by
  ext i
  simp [oseen_apply, coeff_ofReal ht]

theorem norm_iteratedPartialDeriv_oseen_le (is : List (Fin 3)) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A → ∀ x,
      ‖iteratedPartialDeriv is (oseen z) x‖ ≤ C / (√(re z) + ‖x‖) ^ (4 + is.length) := by
  obtain ⟨C, hC, h⟩ := (profile_oseen (𝕜 := 𝕜)).envelope_iteratedPartialDeriv is A
  refine ⟨C, hC, fun hz hs x => ((h hz hs).bound x).trans_eq ?_⟩
  rw [show (↑(3 : ℕ) : ℝ) + (1 + is.length) = 4 + is.length by push_cast; ring,
    critical_factor hz, ← Real.rpow_natCast]
  push_cast
  rfl

/-! ## Expressing the kernel via differential operators -/

private def tensor (f : R3 → 𝕜) (T : Mat 3 3 𝕜) : R3 → Mat 3 3 𝕜 := (f · • T)

variable {f : R3 → 𝕜}

private theorem smooth_tensor (hf : ContDiff ℝ ∞ f) (T : Mat 3 3 𝕜) :
    ContDiff ℝ ∞ (tensor f T) :=
  hf.smul contDiff_const

private theorem iteratedPartialDeriv_tensor (hf : ContDiff ℝ ∞ f) (T : Mat 3 3 𝕜)
    (is : List (Fin 3)) (x : R3) :
    iteratedPartialDeriv is (tensor f T) x = iteratedPartialDeriv is f x • T :=
  iteratedPartialDeriv_clm is ((ContinuousLinearMap.id 𝕜 𝕜).smulRight T)
    (hf.contDiffAt.of_le (nat_le_infty _))

private theorem iteratedPartialDeriv_matrixDivergence_tensor (hf : ContDiff ℝ ∞ f) (T : Mat 3 3 𝕜)
    (is : List (Fin 3)) (x : R3) (j : Fin 3) :
    iteratedPartialDeriv is (matrixDivergence (tensor f T)) x j =
      ∑ k, iteratedPartialDeriv (is ++ [k]) f x * mentry T j k := by
  rw [iteratedPartialDeriv_op matrixDivergence_op (smooth_tensor hf T)]
  simp [iteratedPartialDeriv_tensor hf, mentry]

private theorem grad_coordDivergence_matrixDivergence_tensor (hf : ContDiff ℝ ∞ f) (T : Mat 3 3 𝕜)
    (x : R3) (i : Fin 3) :
    grad (coordDivergence (matrixDivergence (tensor f T))) x i =
      ∑ j, ∑ k, iteratedPartialDeriv [i, j, k] f x * mentry T j k := by
  have h := contDiff_matrixDivergence (smooth_tensor hf T) succ_infty
  rw [grad_apply]
  refine (iteratedPartialDeriv_op coordDivergence_op h [i] x).trans ?_
  exact Finset.sum_congr rfl fun j _ => iteratedPartialDeriv_matrixDivergence_tensor hf T [i, j] x j

private theorem decomposition (hz : 0 < re z) (T : Mat 3 3 𝕜) :
    (fun x => oseen z x T) = fun x =>
      matrixDivergence (tensor (gaussianKernel z) T) x + grad
        (coordDivergence (matrixDivergence (tensor (potential z) T))) x := by
  ext x i
  rw [oseen_apply, PiLp.add_apply,
    grad_coordDivergence_matrixDivergence_tensor (profile_potential.smooth hz)]
  have h := iteratedPartialDeriv_matrixDivergence_tensor (contDiff_gaussianKernel z) T [] x i
  rw [iteratedPartialDeriv_nil] at h
  rw [h]
  simp [coeff_formula hz, add_mul, Finset.sum_add_distrib]
  rfl

theorem oseen_split (hz : 0 < re z) (x : R3) (T : Mat 3 3 𝕜) :
    oseen z x T =
      T (grad (gaussianKernel z) x) + grad (coordDivergence fun y => T (grad (potential z) y)) x := by
  have h (g : R3 → 𝕜) (hg : ContDiff ℝ ∞ g) : matrixDivergence (tensor g T) = fun y => T (grad g y) := by
    ext y i
    rw [mat_apply]
    refine (iteratedPartialDeriv_matrixDivergence_tensor hg T [] y i).trans ?_
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [congrFun (decomposition hz T) x, h _ (KernelOperators.contDiff_gaussianKernel z),
    h _ (profile_potential.smooth hz)]

private theorem coordLaplacian_tensor (hz : 0 < re z) (T : Mat 3 3 𝕜) :
    coordLaplacian (tensor (potential z) T) = -tensor (gaussianKernel z) T := by
  funext x
  refine (coordLaplacian_clm ((ContinuousLinearMap.id 𝕜 𝕜).smulRight T)
    (profile_potential.cd hz 2)).trans ?_
  rw [coordLaplacian_potential hz, map_neg]
  rfl

theorem coordDivergence_oseen (hz : 0 < re z) (T : Mat 3 3 𝕜) :
    coordDivergence (fun x => oseen z x T) = 0 := by
  have hg := contDiff_matrixDivergence (smooth_tensor (contDiff_gaussianKernel z) T) succ_infty
  have hf := smooth_tensor (profile_potential.smooth hz) T
  have hu := contDiff_matrixDivergence hf succ_infty
  have hv := contDiff_coordDivergence hu succ_infty
  have he : coordLaplacian (matrixDivergence (tensor (potential z) T)) =
      matrixDivergence (coordLaplacian (tensor (potential z) T)) :=
    funext fun _ => matrixDivergence_op.coordLaplacian_comm (hf.contDiffAt.of_le (by decide))
  rw [decomposition hz T]
  funext x
  rw [coordDivergence_op.add (hg.differentiable (by decide) x)
      ((contDiff_grad hv succ_infty).differentiable (by decide) x),
    coordDivergence_grad (hv.contDiffAt.of_le (by decide)),
    coordDivergence_op.coordLaplacian_comm (hu.contDiffAt.of_le (by decide)),
    he, coordLaplacian_tensor hz, matrixDivergence_op.neg_pi, coordDivergence_op.neg_pi]
  exact add_neg_cancel _

theorem curl_oseen (hz : 0 < re z) (T : Mat 3 3 𝕜) :
    curl (fun x => oseen z x T) = curl (matrixDivergence (gaussianKernel z · • T)) := by
  have hg := contDiff_matrixDivergence (smooth_tensor (contDiff_gaussianKernel z) T) succ_infty
  have hv := contDiff_coordDivergence (contDiff_matrixDivergence
    (smooth_tensor (profile_potential.smooth hz) T) succ_infty) succ_infty
  rw [decomposition hz T]
  funext x
  rw [curl_op.add (hg.differentiable (by decide) x)
      ((contDiff_grad hv succ_infty).differentiable (by decide) x),
    curl_grad (hv.contDiffAt.of_le (by decide)), add_zero]
  rfl

end

/-! ## Curl and divergence of the Stokes evolution -/

open scoped FastLp FastOseen

variable {𝕜 : Type} [RCLike 𝕜] {z : 𝕜} {p : ℝ≥0∞}

theorem evolutionOperator_stokes (𝕜 : Type) [RCLike 𝕜] :
    EvolutionOperator (K := FastOseen.Target 𝕜) 1
      (stokes (𝕜 := 𝕜)) oseen (ContinuousLinearMap.id 𝕜 _) where
  sol := solution_oseen
  eq _ _ := by
    funext x
    simp only [convolution_def, ContinuousLinearMap.id_apply, stokes]

variable {u : R3 → Mat 3 3 𝕜}

theorem superposition_stokes (hz : 0 < re z)
    (hp : 1 ≤ p) (hu : MemLp u p volume) :
    Superposition (stokes z u) (fun y x => oseen z x (u y)) :=
  (evolutionOperator_stokes 𝕜).superposition hz hp hu

theorem coordDivergence_stokes (hz : 0 < re z)
    (hp : 1 ≤ p) (hu : MemLp u p volume) :
    coordDivergence (stokes z u) = 0 := by
  funext x
  rw [((superposition_stokes hz hp hu).op coordDivergence_op).eq]
  simp_rw [coordDivergence_oseen hz, Pi.zero_apply, integral_zero]

theorem curl_stokes (hz : 0 < re z)
    (hp : 1 ≤ p) (hu : MemLp u p volume) :
    curl (stokes z u) = curl (matrixDivergence (heat z u)) := by
  funext x
  rw [((superposition_stokes hz hp hu).op curl_op).eq,
    (((superposition_heat hz hp hu).op matrixDivergence_op).op curl_op).eq]
  simp_rw [curl_oseen hz]

end KernelOperators

open KernelOperators
open scoped FastOseen

/-! ## Stokes API -/

export KernelOperators (norm_iteratedPartialDeriv_oseen_le coordDivergence_stokes curl_stokes)

section

variable {𝕜 : Type} [RCLike 𝕜] {z : 𝕜} (hz : 0 < re z)
  {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : R3 → Mat 3 3 𝕜} (hf : MemLp f p volume)

include hz

theorem stokes_congr (h : f =ᵐ[volume] g) : stokes z f = stokes z g :=
  (evolutionOperator_stokes 𝕜).congr hz h

theorem iteratedPartialDeriv_stokes_comm (is : List (Fin 3)) (hf : BoundedContDiff is.length f) :
    iteratedPartialDeriv is (stokes z f) = stokes z (iteratedPartialDeriv is f) :=
  (evolutionOperator_stokes 𝕜).iteratedPartialDeriv_comm hz is hf

include hp hf

theorem contDiff_stokes : ContDiff ℝ ∞ (stokes z f) :=
  (evolutionOperator_stokes 𝕜).smooth hz hp hf

theorem integrable_stokes (is : List (Fin 3)) (x : R3) :
    Integrable (fun y => iteratedPartialDeriv is (oseen z) y (f (x - y))) :=
  (evolutionOperator_stokes 𝕜).integ_iteratedPartialDeriv hz hp hf is x

theorem iteratedPartialDeriv_stokes (is : List (Fin 3)) (x : R3) :
    iteratedPartialDeriv is (stokes z f) x = ∫ y, iteratedPartialDeriv is (oseen z) y (f (x - y)) :=
  congrFun ((evolutionOperator_stokes 𝕜).iteratedPartialDeriv_eq hz hp hf is) x

end

/-- Oseen derivative kernel L¹ bound. -/
def OseenBound (is : List (Fin 3)) (t B : ℝ) :=
  Integrable (fun y => ‖iteratedPartialDeriv is (oseen t) y‖) ∧
  (∫ y, ‖iteratedPartialDeriv is (oseen t) y‖) ≤ B

/-- No regularity needed for the estimate
(the nonintegrable case is trivial by totalization). -/
theorem OseenBound.apply {is} {t B} (h : OseenBound is t B)
    {f : R3 → Mat 3 3} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) (x : R3) :
    ‖∫ y, iteratedPartialDeriv is (oseen t) y (f (x - y))‖ ≤ M * B := by
  refine (norm_integral_le_of_norm_le (h.1.mul_const M) (Eventually.of_forall fun y =>
    (iteratedPartialDeriv is (oseen t) y).le_of_opNorm_le_of_le le_rfl (hf (x - y)))).trans ?_
  rw [integral_mul_const, mul_comm M]
  exact mul_le_mul_of_nonneg_right h.2 ((norm_nonneg _).trans (hf x))

theorem oseen_estimate (is : List (Fin 3)) {ν : ℝ} (hν : 0 < ν) :
    ∃ C ≥ (1 : ℝ), ∀ {t}, 0 < t →
      OseenBound is (ν * t) (C * t ^ (-((1 + is.length : ℝ) / 2))) := by
  have hp := (profile_oseen (𝕜 := ℝ)).diff is
  obtain ⟨C, _, h⟩ := hp.envelope 1
  refine ⟨max 1 (C * decayCost 3 (4 + is.length) 1 * ν ^ (-((1 + is.length : ℝ) / 2))),
    le_max_left .., fun {t} ht => ?_⟩
  have hz := mul_pos hν ht
  have hz' := h (z := ν * t) hz ⟨hz.le, by simp [abs_of_pos hν, abs_of_pos ht]⟩
  have b := hz'.integral_moment (le_refl 0)
    (by norm_num; linarith) (hp.smooth hz).continuous
  simp only [Real.rpow_zero, one_mul, RCLike.re_to_real, sub_zero, zero_sub, neg_div,
    Real.mul_rpow hν.le ht.le, ← mul_assoc] at b
  exact ⟨b.1, b.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

theorem oseen_estimate₀ {ν : ℝ} (hν : 0 < ν) :
    ∃ C ≥ (1 : ℝ), ∀ {t}, 0 < t →
      OseenBound [] (ν * t) (C * t ^ (-(1 / 2 : ℝ))) := by
  simpa using oseen_estimate [] hν

end HeatKernel

end

end OAI.Analysis
