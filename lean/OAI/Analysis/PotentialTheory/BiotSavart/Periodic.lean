module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.Fourier.RectangularTorus.Lattice
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import OAI.Analysis.Fourier.RectangularTorus.Definition
import OAI.Analysis.PotentialTheory.BiotSavart.ProofBiot
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Fourier.RectangularTorus.Energy

/-!
# Periodic Biot–Savart

See Paper III, § “A solenoidal extension and its bounds”.

On a torus of period `L`, the chamber velocity operator `biotSavart L` uses a cutoff
Newtonian potential. This permits exact matching with the whole-space law on
all workspace separations; see `biotSavart_periodize_near`. It differs from the
usual periodic velocity operator `bsPer L` by a smooth convolution operator.
The latter inverts curl on mean-zero solenoidal fields.

Results under `[KernelTheory]`.

* `curl_bsPer_solenoidal`, `jetNorm_bsPer`
* `perL2_biotSavart`, `perL2_partialDeriv_biotSavart`, `perL2_biotSavart_curl` (for `biotSavart`)
* `patch_est`: kernel correction is Gevrey at the period scale
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

noncomputable section

namespace BiotSavart

open Set Metric _root_.MeasureTheory Filter
open scoped FastNormed FastVector ContDiff Topology

public section

/-! ## Exact matching -/

open Function

variable {𝕜 : Type} [RCLike 𝕜] {L : ℝ}

section
variable [KernelTheory]

lemma biotSavart_periodize {f : R3 → V 3 𝕜} {r : ℝ} (hL : 0 < L) (hf : support f ⊆ closedBall 0 r)
    {x : R3} (hx : ‖x‖ + r ≤ L / 4) :
    biotSavart L (periodize L f) x = biotSavart 0 f x := by
  have hs : support f ⊆ closedBall x (L / 4) :=
    hf.trans (closedBall_subset_closedBall' (by rwa [dist_zero_left, add_comm]))
  refine (biotSavart_congr hL ?_).trans (biotSavart_near hs)
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  exact periodize_of_norm hL hf ((norm_le_norm_sub_add y x).trans_lt (by linarith))

lemma biotSavart_periodize_near {f : R3 → V 3 𝕜} (hL : 0 < L)
    (hf : support f ⊆ closedBall 0 (L / 16)) {x : R3} (hx : x ∈ closedBall 0 (L / 16)) :
    biotSavart L (periodize L f) =ᶠ[𝓝 x] biotSavart 0 f := by
  rw [mem_closedBall, dist_zero_right] at hx
  have h : ∀ᶠ z in 𝓝 x, ‖z‖ < L / 8 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h] with z hz
  exact biotSavart_periodize hL hf (by linarith)

end

/-! ## Local adjoint identity for Biot–Savart

For continuous fields (possibly nonperiodic), the integral identity
`biotSavart_adjoint` localizes to a box, when one of the fields is supported near
the center and the kernel truncation isn't too wide.
-/

variable {f g : R3 → V 3 𝕜} {D : ℝ}

theorem dot_integrable (L : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x => dot (f x) (g x)) (volume.restrict (perBox L)) :=
  continuous_integrableOn_perBox (hf := (((dotCLM 𝕜).continuous.comp hf).clm_apply hg)) L

lemma dot_box (hf : support f ⊆ perBox L) :
    ∫ x in perBox L, dot (f x) (g x) = ∫ x, dot (f x) (g x) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have : f x = 0 := by by_contra h; exact hx (hf h)
  rw [this, dot_zero_left]

variable [KernelTheory]

theorem supp_biotSavart
    (hD : 0 < D) (hd : D ≤ L) (hf : support f ⊆ closedBall 0 (L / 64)) :
    support (biotSavart D f) ⊆ closedBall 0 (2 * L / 5) := by
  intro x hx
  by_contra hx'
  apply hx
  apply biotSavart_vanish hD
  intro y hy
  by_contra he
  exact hx' (closedBall_subset_closedBall' (by linarith [mem_closedBall.mp (hf he)])
    (mem_closedBall_comm.mp hy))

lemma biotSavart_adjoint_box (hD : 0 < D) (hd : D ≤ L)
    (hf : Continuous f) (hg : Continuous g) (hs : support f ⊆ closedBall 0 (L / 64)) :
    ∫ x in perBox L, dot (f x) (biotSavart D g x) =
      ∫ x in perBox L, dot (biotSavart D f x) (g x) := by
  have box : closedBall (0 : R3) (2 * L / 5) ⊆ perBox L :=
    (closedBall_subset_ball (by linarith)).trans (ball_subset_perBox L)
  have hs' := supp_biotSavart hD hd hs
  rw [dot_box (hs.trans ((closedBall_subset_closedBall (by linarith)).trans box)),
    dot_box (hs'.trans box),
    biotSavart_adjoint hf hg (.of_support_subset_isCompact (isCompact_closedBall ..) hs) (.inl hD)]

end

/-! ## Switching to the exact torus velocity -/

@[expose] public section

/-- Solve away the cutoff Newton kernel's error, leaving just the mean mode. -/
def IsGreenPatch (g : R3 → ℝ) : Prop :=
  IsPer 1 g ∧ ContDiff ℝ ∞ g ∧
    ∀ x, coordLaplacian g x = 1 - periodize 1 (newtonError 1) x

def greenPatch (L : ℝ) (x : R3) : ℝ :=
  L⁻¹ * Classical.epsilon IsGreenPatch (L⁻¹ • x)

/-- Velocity kernel difference. -/
def bsPatch {𝕜 : Type} [RCLike 𝕜] (L : ℝ) (x : R3) : V 3 𝕜 →L[ℝ] V 3 𝕜 :=
  (crossCLM 𝕜 (ofRealVec 𝕜 (grad (greenPatch L) x))).restrictScalars ℝ

/-- Smooth velocity correction, via the periodic patch. -/
def bsPatchOp {𝕜 : Type} [RCLike 𝕜] (L : ℝ) (f : R3 → V 3 𝕜) (x : R3) : V 3 𝕜 :=
  ∫ y in perBox L, bsPatch L (x - y) (f y)

/-- Exact periodic velocity operator. -/
def bsPer {𝕜 : Type} [RCLike 𝕜] (L : ℝ) (f : R3 → V 3 𝕜) : R3 → V 3 𝕜 :=
  biotSavart L f + bsPatchOp L f

def PatchBound (C : ℝ) : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {L}, 0 < L → ∀ k,
    JetBoundOn k 2 (L / (4 * newtonC)) (bsPatch (𝕜 := 𝕜) L) univ (C / L ^ 2)

def patchC : ℝ := Classical.epsilon PatchBound

def bsPerC : ℝ := max (shellC 3 * newtonC + patchC)
  (max (1 + patchC) (1 + 12 * newtonC * patchC))

end

namespace KernelProof

variable {L : ℝ} {𝕜 : Type} [RCLike 𝕜] {f : R3 → V 3 𝕜}
variable {D : (R3 → V 3 𝕜) → R3 → V 3 𝕜} {A : Fin 3 → V 3 𝕜 →L[ℝ] V 3 𝕜}

/-!
## Spectral estimates

The exact periodic velocity is the curl of a potential solving Poisson.
First, study that Poisson equation with Fourier analysis, independently
of kernel formulas.
-/

structure Inverts (L : ℝ) (f u : R3 → V 3 𝕜) : Prop where
  pos : 0 < L
  smooth : ContDiff ℝ 1 f
  periodic : IsPer L f
  two : ContDiff ℝ 2 u
  per : IsPer L u
  coordLaplacian : coordLaplacian u = -f + fun _ => perAvg L f

theorem diff_cont (hD : IsDiffOp D A) (hf : ContDiff ℝ 1 f) : Continuous (D f) :=
  (contDiff_diffOp (hf := hf) hD (m := 0) (by simp)).continuous

theorem hart_curl (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hp : IsPer L f) (k : Fin 3 → ℤ) :
    ‖perHartley L (curl f) k‖ ≤ ‖perFreq L k‖ * ‖perHartley L f (-k)‖ := by
  rw [IsDiffOp.perHartley (h := curl_op) hL hf hp, curlSym, norm_neg]
  exact (norm_cross_le _ _).trans_eq (by rw [norm_ofRealVec])

namespace Inverts

variable {u : R3 → V 3 𝕜} (h : Inverts L f u)
include h

theorem one : ContDiff ℝ 1 u := h.two.of_le (by norm_num)

theorem curl_one : ContDiff ℝ 1 (curl u) := contDiff_curl h.two (by norm_num)

theorem mode {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    ‖perFreq L k‖ ^ 2 • perHartley L u k = perHartley L f k := by
  have e := (perHartley_coordLaplacian h.pos h.two h.per k).symm
  rwa [h.coordLaplacian, Pi.add_def, Pi.neg_def,
    perHartley_add L (f := fun x => -f x) h.smooth.continuous.neg continuous_const,
    perHartley_neg, perHartley_const h.pos, ite_eq_right hk, add_zero, neg_smul, neg_inj] at e

theorem curl_mode (k : Fin 3 → ℤ) :
    ‖perFreq L k‖ * ‖perHartley L (curl u) (-k)‖ ≤ ‖perHartley L f k‖ := by
  by_cases hk : k = 0
  · rw [hk, perFreq_zero, norm_zero, zero_mul]
    exact norm_nonneg _
  refine (mul_le_mul_of_nonneg_left (hart_curl h.pos h.one h.per (-k))
    (norm_nonneg _)).trans_eq ?_
  rw [perFreq_neg, norm_neg, neg_neg, ← mul_assoc, ← sq, ← h.mode hk, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]

theorem div_zero (hd : coordDivergence f = 0) : coordDivergence u = 0 := by
  have hc : ContDiff ℝ 1 (coordDivergence u) := contDiff_coordDivergence h.two (by norm_num)
  refine eq_zero_of_perHartley h.pos hc.continuous h.per.coordDivergence fun k => ?_
  by_cases hk : k = 0
  · rw [hk, perHartley_at_zero, perAvg,
      IsDiffOp.integral_perBox coordDivergence_op h.pos h.one h.per, smul_zero]
  · have hk' := neg_ne_zero.mpr hk
    have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (perFreq_ne_zero h.pos hk'))
    rw [IsDiffOp.perHartley (h := coordDivergence_op.restrict)
      h.pos h.one h.per, ← smul_eq_zero_iff_right hn, smul_neg,
      ← map_smul, h.mode hk', ← (IsDiffOp.perHartley
        (h := coordDivergence_op.restrict)) h.pos h.smooth h.periodic, hd,
      perHartley_zero]

theorem exact_curl (hd : coordDivergence f = 0) (ha : perAvg L f = 0) : curl (curl u) = f := by
  rw [curl_formula h.two h.coordLaplacian, h.div_zero hd, grad_op.zero, add_zero, ha]
  exact sub_zero _

omit h in
private theorem modes_l2 (e : Equiv.Perm (Fin 3 → ℤ)) (hL : 0 < L)
    (hf : Continuous f) (hu : Continuous u)
    (hp : IsPer L f) (hq : IsPer L u)
    {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ k, ‖perHartley L f (e k)‖ ≤ C * ‖perHartley L u k‖) :
    perL2 L f ≤ C * perL2 L u := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (perL2_nonneg ..))
  rw [mul_pow]
  refine hasSum_le (fun k => ?_) (e.hasSum_iff.mpr (hasSum_perL2 hL hf hp))
    ((hasSum_perL2 hL hu hq).mul_left _)
  rw [← mul_pow, mul_left_comm C]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (bound k) (Real.sqrt_nonneg _)) _

theorem curl_l2 : perL2 L (curl u) ≤ L * perL2 L f := by
  refine modes_l2 (Equiv.neg _) h.pos h.curl_one.continuous h.smooth.continuous
    h.per.curl h.periodic h.pos.le fun k => ?_
  rw [show Equiv.neg _ k = -k from rfl]
  by_cases hk : k = 0
  · have := hart_curl h.pos h.one h.per (-k)
    rw [perFreq_neg, hk, perFreq_zero, norm_neg, norm_zero, zero_mul] at this
    rw [hk]
    exact this.trans (mul_nonneg h.pos.le (norm_nonneg _))
  have hk' := one_le_norm_index hk
  calc
    _ ≤ (L * ‖perFreq L k‖) * _ :=
      le_mul_of_one_le_left (norm_nonneg _) (hk'.trans (norm_le_mul_norm_perFreq h.pos k))
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.curl_mode k) h.pos.le

theorem diff_l2 (hD : IsDiffOp D A)
    (bound : ∀ {g}, ContDiff ℝ 1 g → IsPer L g → ∀ k,
      ‖perHartley L (D g) k‖ ≤ ‖perFreq L k‖ * ‖perHartley L g (-k)‖) :
    perL2 L (D (curl u)) ≤ perL2 L f := by
  refine (modes_l2 (Equiv.refl _) h.pos (diff_cont hD h.curl_one) h.smooth.continuous
    (h.per.curl.diffOp hD) h.periodic zero_le_one (fun k => ?_)).trans_eq (one_mul _)
  rw [one_mul]
  exact (bound h.curl_one h.per.curl k).trans (h.curl_mode k)

end Inverts

/-!
## Green patch

On the unit torus, the patch is a smooth solution to Poisson given by
Fourier analysis. Its stronger Gevrey estimate follows by applying the
cutoff Newtonian potential to both sides of the PDE.
-/

section

variable [KernelTheory]

-- At unit scale:
def rhs : R3 → ℝ := fun x => 1 - periodize 1 (newtonError 1) x
abbrev patch := Classical.epsilon IsGreenPatch

omit [KernelTheory] in
theorem cd_per_error (hL : 0 < L) : ContDiff ℝ ∞ (periodize L (newtonError L)) :=
  contDiff_periodize hL (by linarith) (support_error L) (error_smooth L)

theorem patch_spec :
    IsPer 1 patch ∧ ContDiff ℝ ∞ patch ∧ ∀ x, coordLaplacian patch x = rhs x := by
  refine Classical.epsilon_spec (p := IsGreenPatch) ?_
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hi : Integrable (newtonError 1) volume :=
    (error_smooth 1).continuous.integrable_of_hasCompactSupport (error_compact 1)
  have ha : perAvg 1 (periodize 1 (newtonError 1)) = 1 := by
    rw [perAvg, integral_perBox_periodize h1 hi, integral_newtonError h1,
      one_pow, inv_one, one_smul]
  obtain ⟨u, hu, hp, -, he⟩ := exists_per_coordLaplacian h1
    (cd_per_error h1).neg (isPer_periodize _ _).neg
  refine ⟨u, hp, hu, fun x => ?_⟩
  rw [he, perAvg_neg, ha, sub_neg_eq_add, add_comm]
  rfl

theorem smooth_patch : ContDiff ℝ ∞ (greenPatch L) :=
  contDiff_const.mul (patch_spec.2.1.comp (contDiff_id.const_smul L⁻¹))

theorem per_patch (hL : 0 < L) : IsPer L (greenPatch L) := by
  intro i x
  unfold greenPatch
  rw [smul_add, smul_smul, inv_mul_cancel₀ hL.ne']
  exact congrArg _ (patch_spec.1 i _)

theorem coordLaplacian_patch (hL : 0 < L) (x) :
    coordLaplacian (greenPatch L) x = (L ^ 3)⁻¹ - periodize L (newtonError L) x := by
  change coordLaplacian (fun y => L⁻¹ • patch (L⁻¹ • y)) x = _
  rw [coordLaplacian_const_smul, coordLaplacian_comp_smul, patch_spec.2.2, rhs, smul_smul,
    ← pow_succ', inv_pow, smul_eq_mul, mul_sub, mul_one]
  congr 1
  unfold periodize
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← newtonError_scale hL, mul_one, smul_add, smul_inv_smul₀ hL.ne']
  have he : L • perShift 1 k = perShift L k := by ext; simp
  rw [he]

theorem unit_jetNorm : ∃ A, ∀ k x, JetBoundAt k 2 (1 / newtonC) patch x A := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨B, hB⟩ := patch_spec.1.exists_norm_le h1 patch_spec.2.1.continuous
  have he : patch = fun x => newtonErrorOp 1 patch x - newtonianPotential 1 rhs x := by
    funext x
    rw [← funext patch_spec.2.2,
      newtonianPotential_coordLaplacian (patch_spec.2.1.of_le (by norm_cast)) (.inl h1)]
    simp only [Pi.add_apply, Pi.neg_apply]
    abel
  refine ⟨newtonC * B + shellC 3 * newtonC * (1 ^ (2 : ℝ) / 2) *
    (‖(1 : ℝ)‖ + newtonC / 1 ^ 3), fun k x => ?_⟩
  have hj : JetBoundOn k 2 (1 / newtonC) rhs univ (‖(1 : ℝ)‖ + newtonC / 1 ^ 3) :=
    (JetBoundOn.const _).sub
      (JetBoundOn.periodize (hj := (newtonEst.newtonError h1 k)) h1 (by norm_num)
      (support_error _))
  rw [he, newtonianPotential_eq_conv]
  exact (newtonErrorOp_jetNorm patch_spec.2.1.continuous h1 x k (fun y _ => hB y)).sub
    ((newtonCLM_bound ℝ).jetNorm_conv (by norm_num) hj.contDiff h1 (.self h1)
      (fun y _ => hj y trivial))

public theorem _root_.OAI.Analysis.PotentialTheory.BiotSavart.patch_est : PatchBound patchC := by
  apply Classical.epsilon_spec (p := PatchBound)
  obtain ⟨B, h⟩ := unit_jetNorm
  refine ⟨12 * newtonC * B, fun {𝕜} _ L hL k x _ => ?_⟩
  have := newtonC_pos
  have hj : JetBoundAt (k + 1) 2 (L / newtonC) (greenPatch L) x (B / L) := by
    rw [one_div] at h
    refine dilate_jetNorm hL (h _ _) fun y => ?_
    rw [greenPatch, inv_smul_smul₀ hL.ne']
  have hd := hj.fderiv_quarter (by positivity)
  rw [div_div, mul_comm newtonC 4] at hd
  let T := diffCLM (gradCoeff (𝕜 := ℝ) (d := 3))
  have hmap : ‖T‖ ≤ 3 := by
    simpa using grad_op.norm_diffCLM (𝕜 := ℝ) (d := 3)
  change JetBoundAt _ _ _ (fun y => realOp (crossCLM 𝕜) (grad (greenPatch L) y)) _ _
  simp only [grad_op.clm_eq]
  refine ((hd.map T).map_of_le_one _ (realOp_norm norm_crossCLM_le)).weaken ?_
  refine (mul_le_mul_of_nonneg_right hmap hd.nonneg).trans_eq ?_
  field_simp
  ring

theorem patch_nonneg : 0 ≤ patchC := by
  simpa using (patch_est (𝕜 := ℝ) zero_lt_one 0 0 trivial).nonneg

end

/-!
## Constructing the potential
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem per_conv {f : R3 → E} (hp : IsPer L f) (κ : R3 → E →L[ℝ] F) :
    IsPer L (kconv κ f) := by
  intro i x
  simp only [conv_shift, add_sub_right_comm x (L • unitVec i), hp i]

theorem box_shift {A B : Type} {κ : R3 → A} {f : R3 → B} (hL : 0 < L)
    (hκ : IsPer L κ) (hp : IsPer L f) (g : A → B → E) (x : R3) :
    ∫ y in perBox L, g (κ (x - y)) (f y) = ∫ y in perBox L, g (κ y) (f (x - y)) := by
  have h : IsPer L (fun y => g (κ (x - y)) (f y)) := by
    intro i y
    dsimp only
    rw [← sub_sub, hκ.sub_period, hp i]
  rw [← integral_perBox_comp_add_left hL h x, ← integral_perBox_comp_neg hL (h.comp_add_left x)]
  simp only [← sub_eq_add_neg, sub_sub_cancel]

theorem restrict_box (L) :
    (volume.restrict (perBox L : Set R3)).restrict (closure (perBox L)) =
    volume.restrict (perBox L) := by
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_self_of_subset_right subset_closure]

theorem box_ijet {k : ℕ} {f : R3 → R3 → E}
    (hf : SpatialContDiffOn k f (closure (perBox L) ×ˢ univ)) (x : R3) :
    IntegralJetAt k (volume.restrict (perBox L)) f (fun z => ∫ y in perBox L, f y z) x := by
  rw [← restrict_box]
  exact SpatialContDiffOn.integralJetAt (hf := hf) _ (isCompact_closure_perBox L) univ_mem

end

def patchOp (L : ℝ) (f : R3 → V 3 𝕜) (x : R3) : V 3 𝕜 :=
  ∫ y in perBox L, greenPatch L (x - y) • f y

def perPotential (L : ℝ) (f : R3 → V 3 𝕜) : R3 → V 3 𝕜 := newtonianPotential L f + patchOp L f

variable [KernelTheory]

theorem patch_jetNorm (hf : Continuous f) (k x) :
    IntegralJetAt k (volume.restrict (perBox L)) (fun y z => greenPatch L (z - y) • f y)
      (patchOp L f) x := by
  refine box_ijet ?_ x
  exact ((cxOn_id.sub (cxOn_param continuousOn_fst)).postcomp _
    (smooth_patch.of_le (nat_le_infty k))).smul
    (cxOn_param (hf.comp continuous_fst).continuousOn)

theorem patch_two (hf : Continuous f) (L) : ContDiff ℝ 2 (patchOp L f) :=
  contDiff_iff_contDiffAt.mpr fun x => (patch_jetNorm hf 2 x).smooth

omit [KernelTheory] in
theorem box_error (hL : 0 < L) (hf : Continuous f) (hp : IsPer L f) (x) :
    ∫ y in perBox L, periodize L (newtonError L) (x - y) • f y = newtonErrorOp L f x := by
  unfold newtonErrorOp
  have hi : Integrable (fun y => newtonError L (x - y) • f y) :=
    (((error_smooth L).continuous.comp (continuous_const.sub continuous_id)).smul hf)
    |>.integrable_of_hasCompactSupport
      (((error_compact L).comp_homeomorph (.subLeft x)).smul_right)
  rw [← integral_perBox_periodize hL hi]
  congr 1
  funext y
  unfold periodize
  rw [← (summable_periodize hL (error_compact L) _).tsum_smul_const, ← (Equiv.neg _).tsum_eq]
  apply tsum_congr
  intro k
  dsimp only
  rw [hp.perShift, show Equiv.neg _ k = -k from rfl, perShift_neg, ← sub_sub, ← sub_eq_add_neg]

theorem patch_coordLaplacian (hL : 0 < L) (hf : Continuous f) (hp : IsPer L f) (x) :
    coordLaplacian (patchOp L f) x = perAvg L f - newtonErrorOp L f x := by
  rw [← (coordLaplacian_scalar (patch_jetNorm hf 2 x) (smooth_patch.of_le (by norm_cast))).eq]
  simp only [coordLaplacian_patch hL, sub_smul]
  rw [integral_sub, box_error hL hf hp, integral_smul, perAvg]
  · exact continuous_integrableOn_perBox (hf := ((continuous_const (y := (L ^ 3)⁻¹)).smul hf)) L
  · exact (((cd_per_error hL).continuous.comp (continuous_const.sub continuous_id)).smul hf)
      |> continuous_integrableOn_perBox L

theorem inverts (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hp : IsPer L f) :
    Inverts L f (perPotential L f) where
  pos := hL
  smooth := hf
  periodic := hp
  two := (contDiff_newtonianPotential_two hf (.inl hL)).add (patch_two hf.continuous L)
  per := by
    refine (per_conv hp (newtonCLM _ L)).add ?_
    intro i x
    simp only [patchOp, add_sub_right_comm x (L • unitVec i), per_patch hL i]
  coordLaplacian := by
    funext x
    rw [perPotential, Pi.add_def, coordLaplacian_add
      (contDiff_newtonianPotential_two hf (.inl hL)).contDiffAt
      (patch_two hf.continuous L).contDiffAt,
      coordLaplacian_newtonianPotential hf (.inl hL), patch_coordLaplacian hL hf.continuous hp]
    simp only [Pi.add_apply]
    abel

theorem curl_per (hL : 0 < L) (hf : Continuous f) :
    curl (perPotential L f) = bsPer L f := by
  have hd := (newtonianPotential_gain hf (.inl hL)).1.differentiable one_ne_zero
  have hp := (patch_two hf L).differentiable (by norm_num)
  funext x
  rw [perPotential, Pi.add_def, bsPer, curl_op.add (hd x)
    (hp x), curl_newtonianPotential hf (.inl hL)]
  exact congrArg (_ + ·) (diff_scalar curl_op curlSym (partialDeriv_scalar (patch_jetNorm hf 1 x)
    (smooth_patch.differentiable (by norm_cast))))

/-!
## Regularity and input-side jet estimate
-/

theorem per_vec (hL : 0 < L) : IsPer L (bsPatch (𝕜 := 𝕜) L) := by
  intro i x
  unfold bsPatch
  rw [(per_patch hL).grad i]

theorem per_corr (hL : 0 < L) (f : R3 → V 3 𝕜) : IsPer L (bsPatchOp L f) := by
  intro i x
  simp only [bsPatchOp, add_sub_right_comm x (L • unitVec i), per_vec hL i]

theorem corr_kernel (hL : 0 < L) : ContDiff ℝ ∞ (bsPatch (𝕜 := 𝕜) L) :=
  contDiff_infty.mpr fun k => (patch_est hL k).contDiff

theorem corr_ijet (hL : 0 < L) (hf : Continuous f) (k x) :
    IntegralJetAt k (volume.restrict (perBox L)) (fun y z => bsPatch L (z - y) (f y))
      (bsPatchOp L f) x :=
  box_ijet (((cxOn_id.sub (cxOn_param continuousOn_fst)).postcomp _
    ((corr_kernel (𝕜 := 𝕜) hL).of_le (nat_le_infty k))).clm_apply
      (cxOn_param (hf.comp continuous_fst).continuousOn)) x

theorem corr_cd (hL : 0 < L) (hf : Continuous f) : ContDiff ℝ ∞ (bsPatchOp L f) :=
  contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr
    fun x => (corr_ijet hL hf k x).smooth

variable {k : ℕ} {σ ρ B : ℝ}

theorem corr_jetNorm (hL : 0 < L) (hf : JetBoundOn k σ ρ f univ B) (hp : IsPer L f) (x) :
    JetBoundAt k σ ρ (bsPatchOp L f) x (patchC * L * B) := by
  have h : IntegralJetAt k (volume.restrict (perBox L))
      (fun y z => bsPatch L y (f (z - y))) (bsPatchOp L f) x := by
    unfold bsPatchOp
    rw [funext (box_shift hL (per_vec (𝕜 := 𝕜) hL) hp (fun T v => T v))]
    refine box_ijet ?_ x
    exact (cxOn_param ((corr_kernel (𝕜 := 𝕜) hL).continuous.comp
      continuous_fst).continuousOn).clm_apply
        ((cxOn_id.sub (cxOn_param continuousOn_fst)).postcomp f hf.contDiff)
  have hi : Integrable (fun _ : R3 => patchC / L ^ 2 * B) (volume.restrict (perBox L)) :=
    continuous_integrableOn_perBox (hf := continuous_const) L
  refine (h.bound hi (Eventually.of_forall fun y =>
    ((jetNorm_sub (hf (x - y) trivial)).map _).weaken (mul_le_mul_of_nonneg_right
      (patch_est (𝕜 := 𝕜) hL 0 y trivial).norm_le (hf x trivial).nonneg))).weaken ?_
  rw [setIntegral_const, real_volume_perBox hL, smul_eq_mul]
  exact le_of_eq (by field_simp)

/-!
## Chamber energy estimates

Write `biotSavart` as the exact inverse minus the smooth correction, and
combine Parseval bounds with pointwise estimates.
-/

theorem corr_l2_jetNorm (hL : 0 < L) (hf : Continuous f) (k x) :
    JetBoundAt k 2 (L / (4 * newtonC)) (bsPatchOp L f) x (patchC * L * perL2 L f / √(L ^ 3)) := by
  let M := patchC / L ^ 2
  have hi : Integrable (fun y => M * ‖f y‖) (volume.restrict (perBox L)) :=
    continuous_integrableOn_perBox (hf := (continuous_const.mul hf.norm)) L
  refine ((corr_ijet hL hf k x).bound hi (Eventually.of_forall fun y =>
    (jetNorm_sub (patch_est hL k (x - y) trivial)).clm_apply (.const _))).weaken ?_
  have h := integral_mul_le_perL2 L (f := fun _ => M) continuous_const hf
  rw [perL2_const hL] at h
  simp only [Real.norm_of_nonneg (show 0 ≤ M from div_nonneg patch_nonneg (sq_nonneg L))] at h
  refine h.trans_eq ?_
  dsimp [M]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

omit [KernelTheory] in
theorem l2_val (hL : 0 < L) (h : ∀ x, ‖f x‖ ≤ B / √(L ^ 3)) : perL2 L f ≤ B :=
  (perL2_le_const hL (fun x _ => h x)).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem corr_l2 (hL : 0 < L) (hf : Continuous f) :
    perL2 L (bsPatchOp L f) ≤ patchC * L * perL2 L f :=
  l2_val hL fun x => (corr_l2_jetNorm hL hf 0 x).norm_le

theorem corr_l2_diff (hD : IsDiffOp D A) (hL : 0 < L) (hf : Continuous f) :
    perL2 L (D (bsPatchOp L f)) ≤ 12 * newtonC * patchC * perL2 L f := by
  have := newtonC_pos
  refine l2_val hL fun x =>
    ((corr_l2_jetNorm hL hf 1 x).diffOp (k := 0) hD (by positivity)).norm_le.trans_eq ?_
  norm_num [pdCost]
  field_simp
  ring

omit [KernelTheory] in
theorem cost : 1 + patchC ≤ bsPerC := le_max_of_le_right (le_max_left _ _)

theorem chamber (hL : 0 < L) (hf : Continuous f) :
    biotSavart L f = curl (perPotential L f) - bsPatchOp L f := by
  rw [curl_per hL hf, bsPer]
  exact (add_sub_cancel_right _ _).symm

theorem biotSavart_l2_diff (hD : IsDiffOp D A) (hL : 0 < L) (hf : ContDiff ℝ 1 f)
    (hp : IsPer L f) (bound : ∀ {g}, ContDiff ℝ 1 g → IsPer L g → ∀ k,
      ‖perHartley L (D g) k‖ ≤ ‖perFreq L k‖ * ‖perHartley L g (-k)‖) :
    perL2 L (D (biotSavart L f)) ≤ bsPerC * perL2 L f := by
  have h := inverts hL hf hp
  have hu := h.curl_one
  have hv : ContDiff ℝ 1 (bsPatchOp L f) := (corr_cd hL hf.continuous).of_le (by norm_cast)
  have he : D (biotSavart L f) = D (curl (perPotential L f)) - D (bsPatchOp L f) := by
    rw [chamber hL hf.continuous]
    exact funext fun x => hD.sub (hu.differentiable one_ne_zero x)
      (hv.differentiable one_ne_zero x)
  rw [he]
  refine (perL2_sub_le L (diff_cont hD hu) (diff_cont hD hv)).trans ?_
  refine (add_le_add (h.diff_l2 hD bound) (corr_l2_diff hD hL hf.continuous)).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (perL2_nonneg _ _)

end KernelProof

/-! ## Exact periodic velocity and energy bounds -/

public section

open KernelProof

variable [KernelTheory] {L : ℝ} {𝕜 : Type} [RCLike 𝕜] {f : R3 → V 3 𝕜}

theorem bsPerC_pos : 0 < bsPerC :=
  lt_of_lt_of_le (add_pos_of_pos_of_nonneg zero_lt_one patch_nonneg) cost

theorem bsPer_isPer (hp : IsPer L f) (hL : 0 < L) : IsPer L (bsPer L f) :=
  (per_conv hp (bsKernel _)).add (per_corr hL _)

theorem contDiff_bsPer (hL : 0 < L) {k : ℕ∞}
    (hf : ContDiff ℝ k f) : ContDiff ℝ k (bsPer L f) :=
  (contDiff_biotSavart hf (.inl hL)).add
    ((corr_cd hL hf.continuous).of_le (by norm_cast; exact le_top))

theorem curl_bsPer_solenoidal (hL : 0 < L)
    (hf : ContDiff ℝ 1 f) (hp : IsPer L f)
    (hd : coordDivergence f = 0) (h0 : perAvg L f = 0) : curl (bsPer L f) = f := by
  rw [← curl_per hL hf.continuous]
  exact (inverts hL hf hp).exact_curl hd h0

theorem jetNorm_bsPer (hL : 0 < L) {k σ ρ A}
    (hf : JetBoundOn k σ ρ f univ A) (hp : IsPer L f) :
    JetBoundOn k σ ρ (bsPer L f) univ (bsPerC * L * A) := by
  intro x hx
  refine ((JetBoundOn.biotSavart hf hL x hx).add (corr_jetNorm hL hf hp x)).weaken ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le)
    (hf x hx).nonneg

theorem perL2_biotSavart (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hp : IsPer L f) :
    perL2 L (biotSavart L f) ≤ bsPerC * L * perL2 L f := by
  rw [chamber hL hf.continuous]
  have h := inverts hL hf hp
  refine (perL2_sub_le L h.curl_one.continuous
    (corr_cd hL hf.continuous).continuous).trans ?_
  refine (add_le_add h.curl_l2 (corr_l2 hL hf.continuous)).trans ?_
  rw [← add_mul, ← one_add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost hL.le)
    (perL2_nonneg _ _)

theorem perL2_partialDeriv_biotSavart (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hp : IsPer L f) (i) :
    perL2 L (partialDeriv i (biotSavart L f)) ≤ bsPerC * perL2 L f := by
  refine biotSavart_l2_diff (partialDeriv_op ℝ i) hL hf hp (fun hg hp k => ?_)
  rw [perHartley_partialDeriv hL hg hp, norm_smul, norm_neg]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (norm_nonneg _)

theorem perL2_biotSavart_curl (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hp : IsPer L f) :
    perL2 L (biotSavart L (curl f)) ≤ bsPerC * perL2 L f := by
  rw [biotSavart_curl hf (.inl hL)]
  exact biotSavart_l2_diff curl_op.restrict hL hf hp (hart_curl hL)

end

end BiotSavart

end

end OAI.Analysis.PotentialTheory
