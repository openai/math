module

public import OAI.Analysis.Fourier.RectangularTorus.Lattice
public import OAI.Analysis.VectorCalculus.DifferentialForms
public import OAI.Analysis.VectorCalculus.Identities
public import OAI.Analysis.VectorCalculus.PartialDerivatives
import OAI.Analysis.VectorCalculus.LieDerivative
import OAI.Analysis.VectorCalculus.RayIntegrals
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Integration on the torus

Normalized and unnormalized integrals over the half-open box. We show it is a
fundamental domain, enabling change of variables and unfolding of lattice sums.
We also collect periodicity and integration-by-parts identities for our
differential operators, including adjoints under pairing.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

namespace RectangularTorus

open _root_.MeasureTheory Filter
open scoped FastNormed FastVector

/-! ## Period averages -/

section

variable {d : ℕ} {E F 𝕜 : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [RCLike 𝕜]
variable {L : ℝ} {f g : V d → E}

theorem perAvg_congr (h : Set.EqOn f g (perBox L)) :
    perAvg L f = perAvg L g := by
  rw [perAvg, perAvg, setIntegral_congr_fun (measurableSet_perBox L) h]

theorem integral_perBox_eq (hL : 0 < L) (f : V d → E) :
    (∫ x in perBox L, f x) = L ^ d • perAvg L f := by
  rw [perAvg, smul_inv_smul₀ (pow_ne_zero _ hL.ne')]

@[simp] theorem perAvg_zero (L : ℝ) : perAvg L (0 : V d → E) = 0 := by simp [perAvg]

theorem perAvg_const [CompleteSpace E] (hL : 0 < L) (c : E) :
    perAvg L (fun _ : V d => c) = c := by
  rw [perAvg, setIntegral_const, real_volume_perBox hL, inv_smul_smul₀ (pow_ne_zero _ hL.ne')]

theorem perAvg_add (hf : IntegrableOn f (perBox L)) (hg : IntegrableOn g (perBox L)) :
    perAvg L (fun x => f x + g x) = perAvg L f + perAvg L g := by
  rw [perAvg, integral_add hf hg, smul_add]; rfl

theorem perAvg_sub (hf : IntegrableOn f (perBox L)) (hg : IntegrableOn g (perBox L)) :
    perAvg L (fun x => f x - g x) = perAvg L f - perAvg L g := by
  rw [perAvg, integral_sub hf hg, smul_sub]; rfl

theorem perAvg_sum {ι : Type*} {s : Finset ι} {f : ι → V d → E}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (perBox L)) :
    perAvg L (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, perAvg L (f i) := by
  rw [perAvg, integral_finsetSum _ hf, Finset.smul_sum]; rfl

theorem perAvg_neg (L : ℝ) (f : V d → E) :
    perAvg L (fun x => -f x) = -perAvg L f := by simp [perAvg, integral_neg]

theorem perAvg_smul [NormedSpace 𝕜 E] (L : ℝ) (c : 𝕜) (f : V d → E) :
    perAvg L (fun x => c • f x) = c • perAvg L f := by
  rw [perAvg, integral_smul, smul_comm, perAvg]

theorem perAvg_smul_const [CompleteSpace E] [NormedSpace 𝕜 E]
    (L : ℝ) (a : V d → 𝕜) (v : E) :
    perAvg L (fun x => a x • v) = perAvg L a • v := by
  rw [perAvg, integral_smul_const, perAvg, smul_assoc]

theorem perAvg_clm [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]
    (A : E →L[𝕜] F) (hf : IntegrableOn f (perBox L)) :
    perAvg L (fun x => A (f x)) = A (perAvg L f) := by
  rw [perAvg, A.integral_comp_comm hf, perAvg]
  exact ((A.restrictScalars ℝ).map_smul _ _).symm

theorem perAvg_nonneg (hL : 0 < L) {f : V d → ℝ} (hf : ∀ x ∈ perBox L, 0 ≤ f x) :
    0 ≤ perAvg L f :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hL.le d))
    (setIntegral_nonneg (measurableSet_perBox _) hf)

theorem perAvg_mono (hL : 0 < L) {f g : V d → ℝ}
    (hf : IntegrableOn f (perBox L)) (hg : IntegrableOn g (perBox L))
    (h : ∀ x ∈ perBox L, f x ≤ g x) :
    perAvg L f ≤ perAvg L g :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg (measurableSet_perBox _) h)
    (inv_nonneg.mpr (pow_nonneg hL.le d))

theorem norm_perAvg_le (hL : 0 < L) (f : V d → E) :
    ‖perAvg L f‖ ≤ perAvg L (fun x => ‖f x‖) := by
  have h := inv_nonneg.mpr (pow_nonneg hL.le d)
  rw [perAvg, norm_smul, Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) h

theorem norm_perAvg_le_const (hL : 0 < L) {C : ℝ} (hf : ∀ x ∈ perBox L, ‖f x‖ ≤ C) :
    ‖perAvg L f‖ ≤ C := by
  have h := norm_setIntegral_le_of_norm_le_const (volume_perBox_lt_top L) hf
  rw [real_volume_perBox hL, integral_perBox_eq hL, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hL.le d), mul_comm C] at h
  exact le_of_mul_le_mul_left h (pow_pos hL d)

theorem perAvg_le_const (hL : 0 < L) {f : V d → ℝ} {C : ℝ} (hf : Continuous f)
    (h : ∀ x ∈ perBox L, f x ≤ C) : perAvg L f ≤ C :=
  (perAvg_mono hL (continuous_integrableOn_perBox (hf := hf) L)
    (continuous_integrableOn_perBox (hf := continuous_const) L) h).trans_eq
    (perAvg_const hL C)

end

/-! ## Fundamental domain; change of variables -/

section

variable {d : ℕ}

def perShiftHom (L : ℝ) : (Fin d → ℤ) →+ V d where
  toFun := perShift L
  map_zero' := perShift_zero L
  map_add' := perShift_add L

/-- The lattice of periods. -/
def perLattice (d : ℕ) (L : ℝ) : AddSubgroup (V d) := (perShiftHom L).range

variable {L : ℝ}

instance : Countable (perLattice d L) :=
  (Set.countable_range (perShiftHom L)).to_subtype

theorem mem_perLattice {x : V d} : x ∈ perLattice d L ↔ ∃ k, perShift L k = x := Iff.rfl

theorem perShift_injective (hL : 0 < L) : Function.Injective (perShift (d := d) L) := by
  intro k j he
  funext i
  have := congrArg (fun x : V d => x i) he
  simpa [hL.ne'] using this

def perShiftEquiv (hL : 0 < L) : (Fin d → ℤ) ≃ perLattice d L :=
  Equiv.ofInjective _ (perShift_injective hL)

@[simp] theorem perShiftEquiv_coe (hL : 0 < L) (k : Fin d → ℤ) :
    (perShiftEquiv hL k : V d) = perShift L k := rfl

theorem fundamental_perBox (hL : 0 < L) :
    IsAddFundamentalDomain (perLattice d L) (perBox (d := d) L) volume := by
  refine .mk' (measurableSet_perBox L).nullMeasurableSet fun x => ?_
  change ∃! a : perLattice d L, (a : V d) + x ∈ perBox L
  obtain ⟨k, hk, hk'⟩ := existsUnique_shift_mem_perBox hL x
  refine ⟨perShiftEquiv hL k, ?_, ?_⟩
  · simpa [add_comm _ x] using hk
  · rintro ⟨a, ha⟩ hx
    obtain ⟨j, rfl⟩ := mem_perLattice.mp ha
    obtain rfl := hk' j (by simpa [add_comm _ x] using hx)
    rfl

variable {E : Type*} {f : V d → E}

theorem IsPer.vadd (hf : IsPer L f) (a : perLattice d L) (x : V d) : f (a +ᵥ x) = f x := by
  obtain ⟨a, k, rfl⟩ := a
  change f (RectangularTorus.perShift L k + x) = _
  rw [add_comm, hf.perShift]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integral is unchanged by measure-preserving changes of variables
which permute translations by lattice points. -/
theorem integral_perBox_comp (hL : 0 < L) (hf : IsPer L f)
    {φ : V d → V d} (hp : MeasurePreserving φ) (hem : MeasurableEmbedding φ)
    (e : perLattice d L ≃ perLattice d L)
    (he : ∀ a x, φ (a +ᵥ x) = e a +ᵥ φ x) :
    (∫ x in perBox L, f (φ x)) = ∫ x in perBox L, f x := by
  have h := fundamental_perBox (d := d) hL
  have hpre := h.preimage_of_equiv hp.quasiMeasurePreserving e.symm.bijective
    (fun a x => by rw [he, e.apply_symm_apply])
  rw [h.setIntegral_eq hpre (f := fun x => f (φ x)) (by intro a x; rw [he, hf.vadd])]
  exact hp.setIntegral_preimage_emb hem _ _

theorem integral_perBox_comp_add_left (hL : 0 < L) (hf : IsPer L f) (b : V d) :
    (∫ x in perBox L, f (b + x)) = ∫ x in perBox L, f x :=
  integral_perBox_comp hL hf (measurePreserving_add_left _ b)
    (MeasurableEquiv.addLeft b).measurableEmbedding (.refl _) (fun a x =>
      add_left_comm b (a : V d) x)

theorem integral_perBox_comp_add_right (hL : 0 < L) (hf : IsPer L f) (b : V d) :
    (∫ x in perBox L, f (x + b)) = ∫ x in perBox L, f x := by
  simpa only [add_comm b] using integral_perBox_comp_add_left hL hf b

theorem integral_perBox_comp_neg (hL : 0 < L) (hf : IsPer L f) :
    (∫ x in perBox L, f (-x)) = ∫ x in perBox L, f x :=
  integral_perBox_comp hL hf (φ := (-·)) (LinearIsometryEquiv.neg ℝ).measurePreserving
    measurableEmbedding_neg (Equiv.neg _) (fun a x => neg_add (a : V d) x)

theorem perAvg_comp_add_left (hL : 0 < L) (hf : IsPer L f) (b : V d) :
    perAvg L (fun x => f (b + x)) = perAvg L f := by
  rw [perAvg, perAvg, integral_perBox_comp_add_left hL hf b]

theorem perAvg_comp_add_right (hL : 0 < L) (hf : IsPer L f) (b : V d) :
    perAvg L (fun x => f (x + b)) = perAvg L f := by
  rw [perAvg, perAvg, integral_perBox_comp_add_right hL hf b]

variable (hL : 0 < L)
include hL

theorem volume_pos_inter_perBox {s : Set (V d)} (hs : s ∈ nhds 0) :
    0 < volume (s ∩ perBox L) :=
  volume.measure_pos_of_mem_nhds (inter_mem hs
    (mem_of_superset (Metric.ball_mem_nhds 0 (half_pos hL)) (ball_subset_perBox L)))

theorem perAvg_pos_at_zero {a : V d → ℝ} (ha : Continuous a)
    (hn : ∀ x, 0 ≤ a x) (h : 0 < a 0) : 0 < perAvg L a := by
  rw [perAvg, smul_eq_mul]
  apply mul_pos (by positivity)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn)
    (continuous_integrableOn_perBox (hf := ha) L)]
  exact volume_pos_inter_perBox hL (ha.isOpen_support.mem_nhds h.ne')

theorem perAvg_pos {a : V d → ℝ} (ha : Continuous a) (hp : IsPer L a)
    (hn : ∀ x, 0 ≤ a x) {x : V d} (h : 0 < a x) : 0 < perAvg L a := by
  rw [← perAvg_comp_add_right hL hp x]
  exact perAvg_pos_at_zero hL (ha.comp (continuous_id.add continuous_const))
    (fun _ => hn _) (by simpa using h)

end

/-! ## Unfolding -/

section

variable {d : ℕ} {L : ℝ} {E : Type*} [NormedAddCommGroup E] {f : V d → E}

theorem periodize_eq_tsum_lattice (hL : 0 < L) (f : V d → E) (x : V d) :
    periodize L f x = ∑' a : perLattice d L, f (a +ᵥ x) := by
  rw [← (perShiftEquiv hL).tsum_eq]
  exact tsum_congr fun k => congrArg f (add_comm x (perShift L k))

/-- End-to-end unfolding over Euclidean space. No compactness needed, so
long as `f` is integrable. (The defining sum can still default to zero on
a null set; we are describing here the intended case of complete E.) -/
theorem integral_perBox_periodize [NormedSpace ℝ E] (hL : 0 < L) (hf : Integrable f) :
    (∫ x in perBox L, periodize L f x) = ∫ x, f x := by
  have h := fundamental_perBox (d := d) hL
  simp_rw [periodize_eq_tsum_lattice hL]
  rw [integral_tsum]
  · exact (h.integral_eq_tsum'' f hf).symm
  · intro a
    exact ((measurePreserving_add_left _ (a : V d)).integrable_comp_of_integrable hf).integrableOn.1
  · rw [← h.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)]
    exact (hasFiniteIntegral_iff_enorm.mp hf.hasFiniteIntegral).ne

end

/-! ## Differentiation preserves periodicity -/

namespace IsPer

variable {d m : ℕ} {L : ℝ} {𝕜 : Type} [RCLike 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
variable {f : V d → E}

theorem fderiv (hf : IsPer L f) : IsPer L (fderiv ℝ f) := by
  intro i x; rw [← fderiv_comp_add_right, funext (hf i)]

theorem iteratedFDeriv (hf : IsPer L f) (k : ℕ) : IsPer L (iteratedFDeriv ℝ k f) := by
  intro i x; rw [← iteratedFDeriv_comp_add_right, funext (hf i)]

theorem partialDeriv (hf : IsPer L f) (i : Fin d) : IsPer L (partialDeriv i f) :=
  hf.fderiv.comp (· (unitVec i))

theorem iteratedPartialDeriv (hf : IsPer L f) (is : List (Fin d)) :
    IsPer L (iteratedPartialDeriv is f) := by
  intro i x; rw [← iteratedPartialDeriv_comp_add_right, funext (hf i)]

theorem coordLaplacian (hf : IsPer L f) : IsPer L (coordLaplacian f) :=
  sum fun i _ => (hf.partialDeriv i).partialDeriv i

theorem advect [NormedSpace 𝕜 E] {u : V d → V d 𝕜} (hu : IsPer L u) (hf : IsPer L f) :
    IsPer L (advect u f) := by
  intro i x; rw [← advect_comp_add_right, funext (hu i), funext (hf i)]

theorem diffOp [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {D : (V d → E) → V d → F}
    {A : Fin d → E →L[𝕜] F} {C : ℝ} (hf : IsPer L f) (h : IsDiffOp D A C) :
    IsPer L (D f) := by
  intro i x; rw [← h.comp_add_right, funext (hf i)]

theorem grad {f : V d → 𝕜} (hf : IsPer L f) : IsPer L (grad f) := hf.diffOp grad_op

theorem coordDivergence {f : V d → V d 𝕜} (hf : IsPer L f) :
    IsPer L (coordDivergence f) := hf.diffOp coordDivergence_op

theorem curl {f : R3 → V 3 𝕜} (hf : IsPer L f) : IsPer L (curl f) := hf.diffOp curl_op

theorem jacobian {f : V d → V m 𝕜} (hf : IsPer L f) : IsPer L (jacobian f) := hf.diffOp jacobian_op

theorem matrixDivergence {f : V d → Mat m d 𝕜} (hf : IsPer L f) : IsPer L (matrixDivergence f) :=
  hf.diffOp matrixDivergence_op

end IsPer

/-! ## Integration by parts -/

section

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {L : ℝ}
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : V d → E} {g : V d → F}

theorem integral_perBox_partialDeriv (hL : 0 < L)
    (hf : ContDiff ℝ 1 f) (hpf : IsPer L f) (i : Fin d) :
    (∫ x in perBox L, partialDeriv i f x) = 0 := by
  -- Differentiate the integral of translates.
  let e : V d := unitVec i
  let μ := volume.restrict (perBox (d := d) L)
  obtain ⟨M, bd⟩ := (hpf.partialDeriv i).exists_norm_le hL (continuous_partialDeriv_of_contDiff hf i)
  have int (t : ℝ) : Integrable (fun x => f (x + t • e)) μ :=
    continuous_integrableOn_perBox (hf := (hf.continuous.comp (continuous_id.add continuous_const))) L
  have meas : AEStronglyMeasurable (fun x => partialDeriv i f (x + (0 : ℝ) • e)) μ := by
    simpa using (continuous_integrableOn_perBox
      (hf := (continuous_partialDeriv_of_contDiff hf i)) L).1
  have hd (x : V d) (t : ℝ) :
      HasDerivAt (fun s => f (x + s • e)) (partialDeriv i f (x + t • e)) t :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul t x e)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t x => partialDeriv i f (x + t • e)) univ_mem
    (Eventually.of_forall fun t => (int t).1) (int 0) meas
    (Eventually.of_forall fun _ _ _ => bd _) (integrable_const M)
    (Eventually.of_forall fun x t _ => hd x t)).2
  simp only [μ, integral_perBox_comp_add_right hL hpf, zero_smul, add_zero] at h
  exact h.unique (hasDerivAt_const ..)

theorem integral_perBox_sum_partialDeriv (hL : 0 < L) {a : Fin d → V d → E}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hp : ∀ i, IsPer L (a i)) :
    (∫ x in perBox L, ∑ i, partialDeriv i (a i) x) = 0 := by
  rw [integral_finsetSum _ (fun i _ => continuous_integrableOn_perBox
    (hf := (continuous_partialDeriv_of_contDiff (ha i) i)) L)]
  exact Finset.sum_eq_zero fun i _ => integral_perBox_partialDeriv hL (ha i) (hp i) i

theorem IsDiffOp.integral_perBox [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {D : (V d → E) → V d → F} {A : Fin d → E →L[𝕜] F} {C : ℝ} (h : IsDiffOp D A C)
    (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hpf : IsPer L f) :
    (∫ x in perBox L, D f x) = 0 := by
  have ha (i) : ContDiff ℝ 1 (fun x => A i (f x)) :=
    ((A i).restrictScalars ℝ).contDiff.comp hf
  have heq (i) (x) := partialDeriv_clm i (A i) (hf.differentiable one_ne_zero x)
  simpa only [heq, h.apply] using integral_perBox_sum_partialDeriv hL ha (fun i => hpf.comp (A i))

theorem integral_perBox_coordDivergence (hL : 0 < L) {u : V d → V d 𝕜} (hu : ContDiff ℝ 1 u)
    (hpu : IsPer L u) : (∫ x in perBox L, coordDivergence u x) = 0 :=
  IsDiffOp.integral_perBox coordDivergence_op hL hu hpu

private theorem split_ibp {u v w : V d → E} (h : (∫ x in perBox L, u x) = 0)
    (hv : Continuous v) (hw : Continuous w) (heq : ∀ x, u x = v x + w x) :
    (∫ x in perBox L, v x) = -(∫ x in perBox L, w x) := by
  simp_rw [heq] at h
  rw [integral_add (continuous_integrableOn_perBox (hf := hv) L)
    (continuous_integrableOn_perBox (hf := hw) L)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem integral_perBox_dot_curl (hL : 0 < L) {u v : R3 → V 3 𝕜}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hpu : IsPer L u) (hpv : IsPer L v) :
    (∫ x in perBox L, dot (u x) (curl v x)) = ∫ x in perBox L, dot (curl u x) (v x) := by
  have h := integral_perBox_coordDivergence hL (contDiff_cross hv hu) (hpv.comp₂ hpu cross)
  rw [← neg_neg (∫ x in perBox L, dot (curl u x) (v x)), ← integral_neg]
  apply split_ibp h
  · exact (contDiff_dot
      (hu.of_le (show (0 : WithTop ℕ∞) ≤ 1 by simp)) (contDiff_curl hv (by simp))).continuous
  · exact (contDiff_dot (contDiff_curl hu (k := 0) (by simp)) (hv.of_le (by simp))).continuous.neg
  · intro x
    rw [coordDivergence_cross (hv.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x),
      dot_comm (v x), sub_eq_add_neg]

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
variable {u : V d → V d 𝕜}

theorem integral_perBox_advect (hL : 0 < L)
    (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) (hpu : IsPer L u) (hpf : IsPer L f) :
    (∫ x in perBox L, advect u f x) = -(∫ x in perBox L, coordDivergence u x • f x) := by
  have ha (i : Fin d) : ContDiff ℝ 1 (fun x => u x i • f x) :=
    contDiff_iff_contDiffAt.mpr fun _ => (contDiffAt_vec_coord hu.contDiffAt i).smul hf.contDiffAt
  apply split_ibp (integral_perBox_sum_partialDeriv hL ha
    (fun i => hpu.comp₂ hpf (fun v y => v i • y)))
  · exact (contDiff_advect (hu.of_le (show (0 : WithTop ℕ∞) ≤ 1 by simp)) hf (by simp)).continuous
  · exact (contDiff_coordDivergence hu (k := 0) (by simp)).continuous.smul hf.continuous
  · intro x
    have hd := hu.differentiable one_ne_zero x
    rw [add_comm, advect, coordDivergence, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [partialDeriv_smul i (differentiableAt_vec_coord hd i)
        (hf.differentiable one_ne_zero x), partialDeriv_val i hd]

theorem integral_perBox_advect_zero (hL : 0 < L)
    (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) (hpu : IsPer L u) (hpf : IsPer L f)
    (hdiv : ∀ x, coordDivergence u x = 0) :
    (∫ x in perBox L, advect u f x) = 0 := by
  rw [integral_perBox_advect hL hu hf hpu hpf]; simp [hdiv]

theorem perAvg_advect_zero (hL : 0 < L)
    (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) (hpu : IsPer L u) (hpf : IsPer L f)
    (hdiv : ∀ x, coordDivergence u x = 0) :
    perAvg L (advect u f) = 0 := by
  rw [perAvg, integral_perBox_advect_zero hL hu hf hpu hpf hdiv, smul_zero]

/-- Integration by parts for advection by an incompressible `u`, in the
context of a bilinear expression. Taking `u` to be a coordinate vector
gives the partial derivative version below. -/
theorem integral_perBox_advect_bil (hL : 0 < L) (B : E →L[𝕜] F →L[𝕜] G)
    (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hpu : IsPer L u) (hpf : IsPer L f) (hpg : IsPer L g)
    (hdiv : ∀ x, coordDivergence u x = 0) :
    (∫ x in perBox L, B (advect u f x) (g x)) = -(∫ x in perBox L, B (f x) (advect u g x)) := by
  have h := integral_perBox_advect_zero hL hu (contDiff_bil_apply (hf := hf) B hg) hpu
    (hpf.comp₂ hpg (fun y z => B y z)) hdiv
  have hu' : ContDiff ℝ 0 u := hu.of_le (by simp)
  apply split_ibp h
  · exact (contDiff_bil_apply
      (hf := (contDiff_advect hu' hf (by simp))) B (hg.of_le (by simp))).continuous
  · exact (contDiff_bil_apply
      (hf := (hf.of_le (by simp))) B (contDiff_advect hu' hg (by simp))).continuous
  · intro x; exact advect_bil u B (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)

theorem integral_perBox_partialDeriv_bil (hL : 0 < L) (B : E →L[𝕜] F →L[𝕜] G)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hpf : IsPer L f) (hpg : IsPer L g)
    (i : Fin d) :
    (∫ x in perBox L, B (partialDeriv i f x) (g x)) =
      -(∫ x in perBox L, B (f x) (partialDeriv i g x)) := by
  simpa only [advect_unitVec] using
    integral_perBox_advect_bil hL B contDiff_const hf hg (IsPer.const (unitVec i)) hpf hpg
      (coordDivergence_op.const _)

end

/-! ## Pairing -/

variable {𝕜 : Type} [RCLike 𝕜]

/-- Pairing on one standard period, **not** divided by volume
(and not conjugating). Bilinear, e.g., on continuous fields. -/
def samplePair (L : ℝ) (f g : R3 → V 3 𝕜) := ∫ x in perBox L, dot (f x) (g x)

variable {f g J : R3 → V 3 𝕜} {L A B : ℝ}

namespace samplePair

lemma dotInt (L : ℝ) (hf : Continuous f) (hJ : Continuous J) :
    IntegrableOn (fun x => dot (f x) (J x)) (perBox L) volume :=
  continuous_integrableOn_perBox (hf := (((dotCLM 𝕜).continuous.comp hf).clm_apply hJ)) L

lemma comm (L : ℝ) (f g : R3 → V 3 𝕜) : samplePair L f g = samplePair L g f := by
  unfold samplePair
  simp_rw [fun x => dot_comm (f x) (g x)]

lemma add (L : ℝ) (hf : Continuous f) (hg : Continuous g) (hJ : Continuous J) :
    samplePair L (f + g) J = samplePair L f J + samplePair L g J := by
  simp only [samplePair, Pi.add_apply, dot_add_left]
  exact integral_add (dotInt L hf hJ) (dotInt L hg hJ)

lemma add_right (L : ℝ) (hf : Continuous f) (hg : Continuous g) (hJ : Continuous J) :
    samplePair L f (g + J) = samplePair L f g + samplePair L f J := by
  rw [comm, add L hg hJ hf, comm L g f, comm L J f]

lemma sub (L : ℝ) (hf : Continuous f) (hg : Continuous g) (hJ : Continuous J) :
    samplePair L (f - g) J = samplePair L f J - samplePair L g J := by
  simp only [samplePair, Pi.sub_apply, dot_sub_left]
  exact integral_sub (dotInt L hf hJ) (dotInt L hg hJ)

lemma sub_right (L : ℝ) (hf : Continuous f) (hg : Continuous g) (hJ : Continuous J) :
    samplePair L f (g - J) = samplePair L f g - samplePair L f J := by
  rw [comm, sub L hg hJ hf, comm L g f, comm L J f]

lemma smul (L : ℝ) (c : 𝕜) (f J : R3 → V 3 𝕜) :
    samplePair L (c • f) J = c * samplePair L f J := by
  simp [samplePair, dot_smul_left, integral_const_mul]

lemma smul_right (L : ℝ) (c : 𝕜) (f J : R3 → V 3 𝕜) :
    samplePair L f (c • J) = c * samplePair L f J := by rw [comm, smul, comm]

@[simp] lemma zero (L : ℝ) (J : R3 → V 3 𝕜) : samplePair L 0 J = 0 := by simp [samplePair]

lemma zero_right (L : ℝ) (f : R3 → V 3 𝕜) : samplePair L f 0 = 0 := by rw [comm, zero]

lemma neg (L : ℝ) (f g : R3 → V 3 𝕜) :
    samplePair L (-f) g = -samplePair L f g := by
  simpa using smul L (-1) f g

lemma neg_right (L : ℝ) (f g : R3 → V 3 𝕜) :
    samplePair L f (-g) = -samplePair L f g := by rw [comm, neg, comm]

section
variable {α : Type*} {a : α → R3 → V 3 𝕜}

lemma sum_right (L : ℝ) (S : Finset α)
    (ha : ∀ i ∈ S, Continuous (a i)) (hg : Continuous g) :
    samplePair L g (∑ i ∈ S, a i) = ∑ i ∈ S, samplePair L g (a i) := by
  simp only [samplePair, Finset.sum_apply, ← dotCLM_apply, map_sum]
  exact integral_finsetSum _ (fun i hi => dotInt L hg (ha i hi))

lemma sum_left (L : ℝ) (S : Finset α)
    (ha : ∀ i ∈ S, Continuous (a i)) (hg : Continuous g) :
    samplePair L (∑ i ∈ S, a i) g = ∑ i ∈ S, samplePair L (a i) g := by
  rw [comm, sum_right L S ha hg]
  exact Finset.sum_congr rfl fun i _ => comm ..

end

lemma norm_bound_of (hL : 0 < L) (h : ∀ x ∈ perBox L, ‖f x‖ * ‖J x‖ ≤ A) :
    ‖samplePair L f J‖ ≤ A * L ^ 3 := by
  rw [← real_volume_perBox hL]
  exact norm_setIntegral_le_of_norm_le_const (volume_perBox_lt_top _)
    (fun x hx => (norm_dot_le ..).trans (h x hx))

lemma norm_bound (hL : 0 < L) (hf : ∀ x ∈ perBox L, ‖f x‖ ≤ A)
    (hJ : ∀ x ∈ perBox L, ‖J x‖ ≤ B) :
    ‖samplePair L f J‖ ≤ A * B * L ^ 3 :=
  norm_bound_of hL fun x hx => mul_le_mul (hf x hx) (hJ x hx)
    (norm_nonneg _) ((norm_nonneg _).trans (hf x hx))

-- Specializations with absolute value on ℝ for easier elaboration.

lemma bound_of {f J : R3 → R3} (hL : 0 < L) (h : ∀ x ∈ perBox L, ‖f x‖ * ‖J x‖ ≤ A) :
    |samplePair L f J| ≤ A * L ^ 3 :=
  norm_bound_of hL h

lemma bound {f J : R3 → R3} (hL : 0 < L) (hf : ∀ x ∈ perBox L, ‖f x‖ ≤ A)
    (hJ : ∀ x ∈ perBox L, ‖J x‖ ≤ B) :
    |samplePair L f J| ≤ A * B * L ^ 3 :=
  norm_bound hL hf hJ

variable (hL : 0 < L)
include hL

lemma curl_adj (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hpf : IsPer L f) (hpg : IsPer L g) :
    samplePair L (curl f) g = samplePair L f (curl g) :=
  (integral_perBox_dot_curl hL hf hg hpf hpg).symm

lemma partialDeriv_adj (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hpf : IsPer L f) (hpg : IsPer L g) (i) :
    samplePair L (partialDeriv i f) g = -samplePair L f (partialDeriv i g) :=
  integral_perBox_partialDeriv_bil hL (dotCLM 𝕜) hf hg hpf hpg i

lemma coordLaplacian_adj (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hpf : IsPer L f) (hpg : IsPer L g) :
    samplePair L (coordLaplacian f) g = samplePair L f (coordLaplacian g) := by
  have split (v : R3 → V 3 𝕜) : coordLaplacian v = ∑ i, partialDeriv i (partialDeriv i v) := by
    funext; rw [coordLaplacian, Finset.sum_apply]
  have hf' i : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv hf i (by decide)
  have hg' i : ContDiff ℝ 1 (partialDeriv i g) := contDiff_partialDeriv hg i (by decide)
  rw [split, split, sum_left L _
    (fun i _ => continuous_partialDeriv_of_contDiff (hf' i) i) hg.continuous,
    sum_right L _ (fun i _ => continuous_partialDeriv_of_contDiff (hg' i) i) hf.continuous]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_adj hL (hf' i) (hg.of_le (by decide)) (hpf.partialDeriv i) hpg,
    partialDeriv_adj hL (hf.of_le (by decide)) (hg' i) hpf (hpg.partialDeriv i), neg_neg]

/-- Transport of a 1-form and the dual Lie bracket operator on vector fields. -/
lemma lie_adj {v : R3 → V 3 𝕜} (hv : ContDiff ℝ 1 v) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hpv : IsPer L v) (hpf : IsPer L f) (hpg : IsPer L g)
    (div : ∀ x, coordDivergence v x = 0) :
    samplePair L (lieOne v f) g = -samplePair L f (lieBracket v g) := by
  apply split_ibp (integral_perBox_advect_zero hL hv (contDiff_dot hf hg) hpv (hpf.comp₂ hpg dot) div)
  · exact (contDiff_dot (contDiff_trAdv (hu := hv) lieOne_op hf (k := 0)
      (by simp)) (hg.of_le (by simp))).continuous
  · exact (contDiff_dot (hf.of_le
      (by simp)) (contDiff_trAdv (hu := hv) lieBracket_op hg (k := 0) (by simp))).continuous
  · exact fun x => (lie_pair v (hf.differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x)).symm

end samplePair

end RectangularTorus

end

end OAI.Analysis.Fourier
