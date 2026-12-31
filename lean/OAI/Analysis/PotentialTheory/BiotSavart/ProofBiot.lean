module

public import OAI.Analysis.PotentialTheory.BiotSavart.KernelProof.ProofConv
public import OAI.Analysis.PotentialTheory.BiotSavart.KernelProof.ProofNewtonJets
public import OAI.Analysis.VectorCalculus.Identities
public import Mathlib.Analysis.Convolution

/-!
# Newtonian and Biot–Savart identities
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

open Set Metric _root_.MeasureTheory Filter
open scoped Topology ContDiff

namespace BiotSavart.KernelProof

open scoped FastVector FastNormed

/-!
## Potential: gain of one derivative and Laplacian identity

Gain on continuous inputs follows from the general theory of positive-order
kernels (after taking one derivative we're still at positive order). For the
Laplacian, apply ordinary differentiation under the integral to the tail,
then shrink the inner truncation radius. On the LHS, convergence follows
by commuting one derivative to the input; on the RHS, `newtonError` tends
to the delta.
-/

section

/-! ### Packaging differentiation through integration

`IntEq` bundles integrability and the integral to make the linearity
steps easy. We will differentiate convolutions with a smooth tail
(using `IntegralJetAt`) and with a singular kernel (using the gain lemma).
-/

section Integral

variable {P : Type} [MeasurableSpace P] {μ : Measure P}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure IntEq (μ : Measure P) (f : P → E) (v : E) : Prop where
  int : Integrable f μ
  eq : ∫ y, f y ∂μ = v

namespace IntEq

variable {f g : P → E} {v w : E}

theorem congr_ae (h : IntEq μ f v) (he : g =ᵐ[μ] f) : IntEq μ g v :=
  ⟨h.int.congr he.symm, (integral_congr_ae he).trans h.eq⟩

theorem congr (h : IntEq μ f v) (he : ∀ y, g y = f y) : IntEq μ g v :=
  h.congr_ae (Eventually.of_forall he)

theorem map [CompleteSpace E] [CompleteSpace F] (h : IntEq μ f v) (T : E →L[ℝ] F) :
    IntEq μ (fun y => T (f y)) (T v) :=
  ⟨T.integrable_comp h.int, by rw [T.integral_comp_comm h.int, h.eq]⟩

theorem add (h : IntEq μ f v) (h' : IntEq μ g w) :
    IntEq μ (fun y => f y + g y) (v + w) :=
  ⟨h.int.add h'.int, by rw [integral_add h.int h'.int, h.eq, h'.eq]⟩

theorem sub (h : IntEq μ f v) (h' : IntEq μ g w) :
    IntEq μ (fun y => f y - g y) (v - w) :=
  ⟨h.int.sub h'.int, by rw [integral_sub h.int h'.int, h.eq, h'.eq]⟩

theorem sum {ι : Type} [Fintype ι] {g : ι → P → E} {w : ι → E} (h : ∀ i, IntEq μ (g i) (w i)) :
    IntEq μ (fun y => ∑ i, g i y) (∑ i, w i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).int, by
    rw [integral_finsetSum _ (fun i _ => (h i).int)]
    exact Finset.sum_congr rfl fun i _ => (h i).eq⟩

theorem diff [CompleteSpace E] [CompleteSpace F]
    {d : ℕ} {D : (V d → E) → V d → F} {A : Fin d → E →L[ℝ] F}
    {C} (hD : IsDiffOp D A C) {g} {x} {v : Fin d → P → E}
      (h : ∀ i, IntEq μ (v i) (partialDeriv i g x)) :
    IntEq μ (fun y => ∑ i, A i (v i y)) (D g x) := by
  rw [hD.apply]
  exact IntEq.sum fun i => (h i).map (A i)

end IntEq

variable {d : ℕ} [CompleteSpace E] {f : P → V d → E} {g : V d → E} {x : V d}

theorem i_iteratedPartialDeriv (is : List (Fin d)) (h : IntegralJetAt is.length μ f g x)
    (hf : ∀ᵐ y ∂μ, ContDiffAt ℝ is.length (f y) x) :
    IntEq μ (fun y => iteratedPartialDeriv is (f y) x) (iteratedPartialDeriv is g x) := by
  have h' : IntEq μ (fun y => iteratedFDeriv ℝ is.length (f y) x)
      (iteratedFDeriv ℝ is.length g x) :=
    ⟨h.int _ le_rfl, (h.eq _ le_rfl).symm⟩
  rw [iteratedPartialDeriv_eq_iteratedFDeriv is h.smooth]
  exact (h'.map (ContinuousMultilinearMap.apply ℝ (fun _ => V d) E
    (fun j => unitVec (is.get j)))).congr_ae
      (hf.mono fun _ hy => iteratedPartialDeriv_eq_iteratedFDeriv is hy)

theorem i_coordLaplacian (h : IntegralJetAt 2 μ f g x)
    (hf : ∀ᵐ y ∂μ, ContDiffAt ℝ 2 (f y) x) :
    IntEq μ (fun y => coordLaplacian (f y) x) (coordLaplacian g x) :=
  IntEq.sum fun i => i_iteratedPartialDeriv [i, i] h (by simpa)

theorem i_partialDeriv (h : IntegralJetAt 1 μ f g x) (i) :
    IntEq μ (fun y => partialDeriv i (f y) x) (partialDeriv i g x) := by
  have h' : IntEq μ (fun y => fderiv ℝ (f y) x) (fderiv ℝ g x) :=
    ⟨h.deriv.1, h.deriv.2.symm⟩
  exact h'.map ((ContinuousLinearMap.apply ℝ E) (unitVec i))

end Integral

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Scalar

variable [CompleteSpace E] {μ : Measure R3}
  {κ : R3 → ℝ} {f g : R3 → E} {x : R3}

theorem coordLaplacian_scalar (h : IntegralJetAt 2 μ (fun y z => κ (z - y) • f y) g x)
    (hκ : ContDiff ℝ 2 κ) :
    IntEq μ (fun y => coordLaplacian κ (x - y) • f y) (coordLaplacian g x) := by
  have hs (y) : ContDiffAt ℝ 2 (fun z => κ (z - y)) x :=
    hκ.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  refine (i_coordLaplacian h
    (Eventually.of_forall fun y => (hs y).smul contDiffAt_const)).congr fun y => ?_
  have e : coordLaplacian (fun z => κ (z - y)) x = coordLaplacian κ (x - y) := by
    simp only [sub_eq_add_neg, coordLaplacian_comp_add_right]
  rw [← e]
  exact (coordLaplacian_clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (f y)) (hs y)).symm

theorem partialDeriv_scalar (h : IntegralJetAt 1 μ (fun y z => κ (z - y) • f y) g x)
    (hκ : Differentiable ℝ κ) (i) :
    IntEq μ (fun y => partialDeriv i κ (x - y) • f y) (partialDeriv i g x) := by
  refine (i_partialDeriv h i).congr fun y => ?_
  have hd : DifferentiableAt ℝ (fun z => κ (z - y)) x :=
    (hκ _).comp x (differentiableAt_id.sub_const _)
  rw [partialDeriv_smul i hd (differentiableAt_const (f y))]
  simp [sub_eq_add_neg, partialDeriv_comp_add_right]

end Scalar

variable {f : R3 → E} {L : ℝ}

/-! ### The Laplacian error as an approximate identity -/

section Error

theorem error_side (hf : Continuous f) (L x) :
    KernelSide (fun z => scaleId E (newtonError L z)) f x :=
  ⟨.inl ((error_compact L).comp_left (map_zero (scaleId E))), hf,
    Eventually.of_forall fun _ _ _ =>
      ((scaleId E).contDiff.comp (error_smooth L)).contDiffAt⟩

theorem error_int (hf : Continuous f) (L x) :
    IntEq volume (fun y => newtonError L (x - y) • f y) (newtonErrorOp L f x) :=
  ⟨((error_side hf L x).ijet 0).integrable, rfl⟩

theorem error_contDiff (hf : Continuous f) (L) : ContDiff ℝ ∞ (newtonErrorOp L f) :=
  contDiff_iff_contDiffAt.mpr fun x => (error_side hf L x).smooth_conv

theorem error_jetNorm (hf : Continuous f) (hL : 0 < L) (x k)
    {A} (ha : 0 ≤ A) (hA : ∀ y, ‖x - y‖ ∈ Icc (L / 4) (3 * L / 8) → ‖f y‖ ≤ A) :
    JetBoundAt k 2 (L / newtonC) (newtonErrorOp L f) x (newtonC * A) := by
  have ts : tsupport (fun z => scaleId E (newtonError L z)) ⊆
      (fun z => ‖z‖) ⁻¹' Icc (L / 4) (3 * L / 8) := by
    refine closure_minimal ?_ (isClosed_Icc.preimage continuous_norm)
    intro z hz
    have ne : newtonError L z ≠ 0 := fun he => hz (by simp [he])
    exact ⟨not_lt.mp fun h => ne (error_inner (.inr h)), not_lt.mp fun h => ne (error_outer h)⟩
  have := newtonianPotential_pos
  have hw := major_ball (s := 3) (R := 3 * L / 8) (by norm_num) (by positivity) x
  have hvol : shellC 3 * ((3 * L / 8) ^ (3 : ℝ) / 3) ≤ L ^ 3 := by
    rw [shell_three, Real.rpow_ofNat]
    calc
      _ = L ^ 3 * (Real.pi * 9 / 128) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [Real.pi_le_four])
  have hm := (hw.weaken hvol).mul (c := newtonC / L ^ 3 * A) (by positivity)
  rw [show newtonC / L ^ 3 * A * L ^ 3 = newtonC * A by field_simp] at hm
  refine (error_side hf L x).major hm fun y _ hy =>
    ⟨_, (estimates.newtonError hL k (x - y) trivial).map_of_le_one _ (scaleId_norm E), ?_⟩
  have hxy : ‖x - y‖ ∈ Icc (L / 4) (3 * L / 8) := ts hy
  have hyb : y ∈ closedBall x (3 * L / 8) := by rw [mem_closedBall', dist_eq_norm]; exact hxy.2
  rw [weight_mem hyb, show (3 : ℝ) - ((3 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (hA y hxy) (by positivity)

theorem error_const [CompleteSpace E] (v : E) (hL : 0 < L)
    (x : R3) : newtonErrorOp L (fun _ => v) x = v := by
  rw [newtonErrorOp, integral_smul_const, integral_sub_left_eq_self, error_integral hL, one_smul]

theorem error_sub {g : R3 → E} (hf : Continuous f) (hg : Continuous g) (L x) :
    newtonErrorOp L (fun y => f y - g y) x = newtonErrorOp L f x - newtonErrorOp L g x :=
  ((error_int hf L x).sub (error_int hg L x)).congr
    (fun _ => smul_sub _ _ _) |>.eq

theorem error_limit [CompleteSpace E] (hf : Continuous f) (x) :
    Tendsto (fun r => newtonErrorOp r f x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have := newtonianPotential_pos
  obtain ⟨δ, hδ, h⟩ := (Metric.continuousAt_iff.mp (hf.continuousAt (x := x)))
    (ε / 2 / newtonC) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  rw [dist_eq_norm, ← error_const (f x) hr.1 x, ← error_sub hf continuous_const]
  have hA (y) (hy : ‖x - y‖ ∈ Icc (r / 4) (3 * r / 8)) : ‖f y - f x‖ ≤ ε / 2 / newtonC := by
    rw [← dist_eq_norm]; rw [← dist_eq_norm, dist_comm] at hy
    exact (h (hy.2.trans_lt (by linarith [hr.2]))).le
  refine (error_jetNorm (f := fun y => f y - f x) (hf.sub continuous_const)
    hr.1 x 0 (by positivity) hA).norm_le.trans_lt ?_
  rw [mul_div_cancel₀ _ this.ne']
  exact half_lt_self he

end Error

/-! ### Commutation -/

variable [RieszTheory]

theorem newtonianPotential_int (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) (x) :
    IntEq volume (fun y => newtonKernel L (x - y) • f y) (newtonianPotential L f x) :=
  ⟨(newtonianPotential_bound_clm E).conv_int (by norm_num) hf hc x, rfl⟩

theorem newtonianPotential_gain (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) :
    ContDiff ℝ 1 (newtonianPotential L f) ∧
      fderiv ℝ (newtonianPotential L f) = kconv (kd (newtonCLM E L)) f :=
  (newtonianPotential_bound_clm E).gain_conv (by norm_num) hf hc

theorem newtonianPotential_partialDeriv_kernel [CompleteSpace E]
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) (i x) :
    IntEq volume (fun y => partialDeriv i (newtonKernel L) (x - y) • f y)
      (partialDeriv i (newtonianPotential L f) x) := by
  have h : IntEq volume (fun y => kd (newtonCLM E L) (x - y) (f y))
      (fderiv ℝ (newtonianPotential L f) x) :=
    ⟨(newtonianPotential_bound_clm E).kd.conv_int
      (by norm_num) hf hc x, by rw [(newtonianPotential_gain hf hc).2]; rfl⟩
  refine (h.map ((ContinuousLinearMap.apply ℝ E) (unitVec i))).congr_ae ?_
  filter_upwards [Measure.ae_ne volume x] with y hy
  have hd := (newtonianPotential_smooth L (sub_ne_zero.mpr (Ne.symm hy))).differentiableAt (by simp)
  exact DFunLike.congr_fun (partialDeriv_clm i (scaleId E) hd).symm (f y)

theorem newtonianPotential_partialDeriv_input (hf : ContDiff ℝ 1 f)
    (hc : 0 < L ∨ HasCompactSupport f) (i) :
    partialDeriv i (newtonianPotential L f) = newtonianPotential L (partialDeriv i f) :=
  (newtonianPotential_bound_clm E).partialDeriv_conv (by norm_num) hf hc i

omit [RieszTheory] in
theorem commute_scalar [CompleteSpace E] [CompleteSpace F]
    {D : (R3 → E) → R3 → F} {A : Fin 3 → E →L[ℝ] F}
    {C} (hD : IsDiffOp D A C) {μ : Measure R3} {w : R3 → ℝ} {g} {x}
    (h : ∀ i, IntEq μ (fun y => w y • partialDeriv i f y) (partialDeriv i g x)) :
    IntEq μ (fun y => w y • D f y) (D g x) :=
  (IntEq.diff hD h).congr fun y => by rw [hD.apply]; simp [Finset.smul_sum]

omit [RieszTheory] in
theorem partialDeriv_cont (hf : ContDiff ℝ 1 f) (i) : Continuous (partialDeriv i f) :=
  (contDiff_partialDeriv hf i (m := 0) (by simp)).continuous

theorem newtonianPotential_partialDeriv_input_int (hf : ContDiff ℝ 1 f)
    (hc : 0 < L ∨ HasCompactSupport f) (i x) :
    IntEq volume (fun y => newtonKernel L (x - y) • partialDeriv i f y)
      (partialDeriv i (newtonianPotential L f) x) := by
  rw [newtonianPotential_partialDeriv_input hf hc]
  exact newtonianPotential_int (partialDeriv_cont hf i)
    (hc.imp_right (hasCompactSupport_partialDeriv · i)) x

theorem newtonianPotential_diff [CompleteSpace E] [CompleteSpace F]
    {D : (R3 → E) → R3 → F} {A : Fin 3 → E →L[ℝ] F}
    {C} (hD : IsDiffOp D A C) (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    newtonianPotential L (D f) = D (newtonianPotential L f) :=
  funext fun x => (commute_scalar hD
    (fun i => newtonianPotential_partialDeriv_input_int hf hc i x)).eq

theorem newtonianPotential_coordLaplacian_comm (hf : ContDiff ℝ 2 f)
    (hc : 0 < L ∨ HasCompactSupport f) :
    newtonianPotential L (coordLaplacian f) = coordLaplacian (newtonianPotential L f) := by
  funext x
  have h (i) : IntEq volume (fun y => newtonKernel L (x - y) • partialDeriv i (partialDeriv i f) y)
      (partialDeriv i (partialDeriv i (newtonianPotential L f)) x) := by
    rw [newtonianPotential_partialDeriv_input (hf.of_le (by norm_num)) hc]
    exact newtonianPotential_partialDeriv_input_int (contDiff_partialDeriv hf i
      (by norm_num)) (hc.imp_right (hasCompactSupport_partialDeriv · i)) i x
  exact ((IntEq.sum h).congr (g := fun y => newtonKernel L (x - y) • coordLaplacian f y)
    (fun _ => Finset.smul_sum ..)).eq

/-! ### Laplacian of the tail potential -/

section Tail

variable {r : ℝ}

omit [RieszTheory] in
theorem newtonianPotential_tail_coordLaplacian_kernel (L r) :
    coordLaplacian (kernelTail newtonKernel L r) = newtonError L - newtonError r := by
  funext x
  by_cases hx : x = 0
  · rw [hx, eventuallyEq_coordLaplacian_eq (tail_near_zero estimates.newtonKernel L r)]
    change coordLaplacian (0 : R3 → ℝ) 0 = _
    simp [newtonError]
  · simp only [newtonError, Pi.sub_apply, hx, ↓reduceIte]
    exact coordLaplacian_sub ((newtonianPotential_smooth L hx).of_le (by norm_cast))
      ((newtonianPotential_smooth r hx).of_le (by norm_cast))

theorem newtonianPotential_tail_ijet (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f)
    (hr : 0 < r) (x k) :
    IntegralJetAt k volume (fun y z => kernelTail newtonKernel L r (z - y) • f y)
      (newtonianPotential L f - newtonianPotential r f) x := by
  have h := newtonianPotential_bound_clm E
  rw [newtonianPotential_eq_conv, newtonianPotential_eq_conv,
    h.split_conv (by norm_num) hf hc hr, add_sub_cancel_left]
  have e : (fun y z => kernelTail newtonKernel L r (z - y) • f y) =
      (fun y z => kernelTail (newtonCLM E) L r (z - y) (f y)) :=
    funext fun y => funext fun z => sub_smul _ _ _
  rw [e]
  exact (kernel_tails h hf hc hr x).ijet k

theorem newtonianPotential_tail_coordLaplacian [CompleteSpace E]
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f)
    (hr : 0 < r) :
    coordLaplacian (newtonianPotential L f - newtonianPotential r f) =
      newtonErrorOp L f - newtonErrorOp r f := by
  funext x
  rw [← (coordLaplacian_scalar (newtonianPotential_tail_ijet hf hc hr x 2)
    ((estimates.newtonKernel.tail_smooth ..).of_le
      (by norm_cast))).eq, newtonianPotential_tail_coordLaplacian_kernel]
  exact (((error_int hf L x).sub (error_int hf r x)).congr (fun _ => sub_smul ..)).eq

end Tail

/-! ### Shrinking the inner radius -/

theorem conv_small {d : ℕ} [NeZero d] {s C} {K : ℝ → V d → E →L[ℝ] F}
    (h : RieszBound s C K) (hs : 0 < s) {f : V d → E} (hf : Continuous f) (x) :
    Tendsto (fun r => kconv (K r) f x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hf.continuousOn
  have ht : Tendsto (fun r => shellC d * C * (r ^ s / s) * A) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r => shellC d * C * (r ^ s / s) * A) 0 :=
      (continuousAt_const.mul
        ((continuousAt_id.rpow_const (.inr hs.le)).div_const _)).mul continuousAt_const
    simpa [Real.zero_rpow hs.ne'] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  exact h.norm_conv_le hs hr.1 (.inl ⟨hr.1, by linarith [hr.1]⟩)
    (fun y hy => hA y (closedBall_subset_closedBall hr.2 hy))

theorem newtonianPotential_partialDeriv_small (hf : Continuous f) (i x) :
    Tendsto (fun r => partialDeriv i (newtonianPotential r f) x) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r => fderiv ℝ (newtonianPotential r f) x) (𝓝[>] 0) (𝓝 0) := by
    refine (conv_small (newtonianPotential_bound_clm E).kd (by norm_num) hf x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [(newtonianPotential_gain hf (.inl hr)).2]
  exact (((ContinuousLinearMap.apply ℝ E) (unitVec i)).continuous.tendsto _).comp h

theorem newtonianPotential_coordLaplacian_small (hf : ContDiff ℝ 1 f) (x) :
    Tendsto (fun r => coordLaplacian (newtonianPotential r f) x) (𝓝[>] 0) (𝓝 0) := by
  have h (i) : Tendsto (fun r => partialDeriv i (partialDeriv i (newtonianPotential r f)) x)
    (𝓝[>] 0) (𝓝 0) := by
    refine (newtonianPotential_partialDeriv_small (partialDeriv_cont hf i) i x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [newtonianPotential_partialDeriv_input hf (.inl hr)]
  simpa [coordLaplacian] using tendsto_finsetSum Finset.univ (fun i _ => h i)

theorem poisson [CompleteSpace E] (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    coordLaplacian (newtonianPotential L f) = -f + newtonErrorOp L f := by
  funext x
  rw [Pi.add_apply, Pi.neg_apply, add_comm, ← sub_eq_add_neg, ← sub_zero (coordLaplacian _ _)]
  refine tendsto_nhds_unique (tendsto_const_nhds.sub (newtonianPotential_coordLaplacian_small hf x))
    ((tendsto_const_nhds.sub (error_limit hf.continuous x)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← Pi.sub_apply, ← newtonianPotential_tail_coordLaplacian hf.continuous hc hr]
  have two {L} (hc : 0 < L ∨ HasCompactSupport f) : ContDiff ℝ 2 (newtonianPotential L f) :=
    (newtonianPotential_bound_clm E).contDiff_conv_succ (by norm_num) (k := 1) hf hc
  exact coordLaplacian_sub (two hc).contDiffAt (two (.inl hr)).contDiffAt

end

/-!
## Biot–Savart

Prove the core identity `curl_newtonianPotential` by differentiation. Also the explicit
kernel formula off zero (whole space), and symmetry under the integral pairing.
-/

variable {𝕜 : Type} [RCLike 𝕜]

/-- First derivatives of a scalar-kernel integral `g`: their combination
under `D` gives the symbol applied to the kernel gradient. -/
theorem diff_scalar {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {D : (R3 → V 3 𝕜) → R3 → F} {A : Fin 3 → V 3 𝕜 →L[𝕜] F}
    (hD : IsDiffOp D A) {B : V 3 𝕜 → V 3 𝕜 → F} (hs : ∀ ξ v, diffSym A ξ v = B ξ v)
    {κ : R3 → ℝ} {f g : R3 → V 3 𝕜} {μ : Measure R3} {x}
    (h : ∀ i, IntEq μ (fun y => partialDeriv i κ (x - y) • f y) (partialDeriv i g x)) :
    D g x = ∫ y, B (ofRealVec 𝕜 (grad κ (x - y))) (f y) ∂μ := by
  rw [← (IntEq.diff hD.restrict h).eq]
  symm
  congr 1
  funext y
  rw [← hs, diffSym, sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_apply, ofRealVec_apply, grad_apply, map_smul,
      ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
    rfl

section Explicit
variable {x : R3}

theorem biotSavart_free (hx : x ≠ 0) (u : V 3 𝕜) :
    bsKernel 0 x u = -(4 * Real.pi * ‖x‖ ^ 3)⁻¹ • cross (ofRealVec 𝕜 x) u := by
  change realOp (crossCLM 𝕜) (grad (newtonKernel 0) x) u = _
  rw [newtonianPotential_grad_eq _ hx, slope_near (.inl le_rfl) (norm_pos_iff.mpr hx), map_smul]
  rfl

end Explicit

section Adjoint

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {κ : V d → E →L[ℝ] E} {f g : V d → E} (B : E →L[ℝ] E →L[ℝ] F)

theorem adj_int (hκ : LocallyIntegrable κ volume) (hf : Continuous f) (hg : Continuous g)
    (hcf : HasCompactSupport f) (hc : HasCompactSupport κ ∨ HasCompactSupport g) :
    Integrable (fun p => B (κ (p.1 - p.2) (f p.2)) (g p.1)) (volume.prod volume) := by
  obtain ⟨S, hs, inc⟩ : ∃ S, IsCompact S ∧ ∀ {x y}, f y ≠ 0 → g x ≠ 0 →
      κ (x - y) ≠ 0 → x - y ∈ S := by
    rcases hc with hc | hc
    · exact ⟨_, hc, fun _ _ hz => subset_tsupport κ hz⟩
    · exact ⟨_, (hc.isCompact.prod hcf.isCompact).image (continuous_fst.sub continuous_snd),
        fun {x y} hf hg _ => ⟨(x, y), ⟨subset_tsupport g hg, subset_tsupport f hf⟩, rfl⟩⟩
  let u (p : V d × V d) := S.indicator κ (p.1 - p.2) (f p.2)
  have hui : Integrable (S.indicator κ) volume :=
    (hκ.integrableOn_isCompact hs).integrable_indicator hs.measurableSet
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hcf
  have hu := hfi.convolution_integrand (ContinuousLinearMap.apply ℝ E) hui
  change Integrable u _ at hu
  obtain ⟨A, hA⟩ := ((hs.prod hcf.isCompact).image
    (continuous_fst.add continuous_snd)).exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable (fun p => B (u p) (g p.1)) (volume.prod volume) := by
    refine ((hu.norm.const_mul ‖B‖).mul_const A).mono'
      (B.aestronglyMeasurable_comp₂ hu.aestronglyMeasurable
        (hg.comp (f := fun p : V d × V d => p.1) continuous_fst).aestronglyMeasurable)
      (.of_forall fun p => (B.le_opNorm₂ _ _).trans ?_)
    by_cases h : u p = 0
    · simp [h]
    have hs : p.1 - p.2 ∈ S := by by_contra hn; exact h (by simp [u, hn])
    have hf : f p.2 ≠ 0 := fun he => h (by simp [u, he])
    exact mul_le_mul_of_nonneg_left (hA p.1
      ⟨(_, _), ⟨hs, subset_tsupport f hf⟩, sub_add_cancel _ _⟩) (by positivity)
  refine hi.congr (Eventually.of_forall fun p => ?_)
  dsimp [u]
  by_cases hy : f p.2 = 0
  · simp [hy]
  by_cases hx : g p.1 = 0
  · simp [hx]
  by_cases hz : κ (p.1 - p.2) = 0
  · simp [Set.indicator, hz]
  rw [indicator_of_mem (inc hy hx hz)]

theorem adj [CompleteSpace E] [CompleteSpace F]
    (hκ : LocallyIntegrable κ volume)
    (hs : ∀ z v w, B (κ z v) w = B v (κ (-z) w))
    (hf : Continuous f) (hg : Continuous g)
    (hcf : HasCompactSupport f) (hc : HasCompactSupport κ ∨ HasCompactSupport g) :
    ∫ x, B (kconv κ f x) (g x) = ∫ y, B (f y) (kconv κ g y) := by
  have e (x) : B (kconv κ f x) (g x) = ∫ y, B (κ (x - y) (f y)) (g x) :=
    ((B.flip (g x)).integral_comp_comm (pos_int hκ hf (.inr hcf) x)).symm
  simp only [e]
  rw [integral_integral_swap (adj_int B hκ hf hg hcf hc)]
  congr 1
  funext y
  rw [kconv, ← (B (f y)).integral_comp_comm (pos_int hκ hg hc y)]
  simp only [hs, neg_sub]

end Adjoint

theorem biotSavart_sym (L z) (v w : V 3 𝕜) :
    dot (bsKernel L z v) w = dot v (bsKernel L (-z) w) := by
  have he : (fun y => newtonKernel L ((-1 : ℝ) • y)) = newtonKernel L := by
    funext y
    simp [newtonKernel]
  have h := grad_op.comp_smul (newtonKernel L) (-1) z
  rw [he, neg_one_smul, neg_one_smul] at h
  change dot (cross (ofRealVec 𝕜 (grad (newtonKernel L) z)) v) w =
    dot v (cross (ofRealVec 𝕜 (grad (newtonKernel L) (-z))) w)
  rw [h, map_neg, cross_neg_left, dot_comm, dot_neg_right,
    dot_cross, cross_skew v, dot_neg_right, neg_neg, dot_cross v]

theorem _root_.OAI.Analysis.PotentialTheory.BiotSavart.kernelTheory [RieszTheory] : KernelTheory where
  toRieszTheory := inferInstance
  newtonEst := estimates
  newtonCLM_bound := newtonianPotential_bound_clm
  newtonError_zero := error_free
  newtonError_eq_zero hx := hx.elim (fun h => error_inner (.inr h)) error_outer
  integral_newtonError := error_integral
  bsKernel_zero_radius := biotSavart_free
  coordLaplacian_newtonianPotential hf _ hc := poisson hf hc
  newtonianPotential_coordLaplacian hf _ hc :=
    (newtonianPotential_coordLaplacian_comm hf hc).trans (poisson (hf.of_le (by norm_num)) hc)
  smooth_newtonErrorOp := error_contDiff
  newtonErrorOp_annulus hf _ hL := error_jetNorm hf hL
  newtonianPotential_diff hD _ hf _ hc := newtonianPotential_diff hD hf hc
  partialDeriv_newtonianPotential hf _ hc i x :=
    let h := newtonianPotential_partialDeriv_kernel hf hc i x
    ⟨h.int, h.eq.symm⟩
  curl_newtonianPotential hf _ hc :=
    funext fun x => diff_scalar curl_op curlSym
      (fun i => newtonianPotential_partialDeriv_kernel hf hc i x)
  coordDivergence_newtonianPotential hf _ hc :=
    funext fun x => diff_scalar coordDivergence_op divgSym
      (fun i => newtonianPotential_partialDeriv_kernel hf hc i x)
  biotSavart_adjoint {𝕜} _ _ _ hf hg hcf L hcg :=
    adj ((dotCLM 𝕜).bilinearRestrictScalars ℝ)
      ((estimates.biotSavart (𝕜 := 𝕜)).locallyIntegrable zero_lt_one L)
      (biotSavart_sym L) hf hg hcf
      (hcg.imp_left estimates.biotSavart.hasCompactSupport)

end BiotSavart.KernelProof

end

end OAI.Analysis.PotentialTheory
