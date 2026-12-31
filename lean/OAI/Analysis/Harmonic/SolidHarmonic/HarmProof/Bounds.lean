module

public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Calculus.JetBounds.Taylor
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Interior
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.ZPow
import OAI.Analysis.VectorCalculus.Identities
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.Analysis.VectorCalculus.RayIntegrals

/-! # The solid harmonic calculus and jet bounds

Here we prove the remainder of `HarmTheory` (beyond `Interior`).
The Taylor jets for scalar and velocity fields evaluate to the
ordinary Taylor polynomial. This gives convergence and translation;
translation itself has polynomial growth in jets by scaling.

* A dilation lemma.
* Apply the Taylor formula to compute gradients by tracing through
  derivatives at zero; the Laplacian pairs with tensor trace.
* The explicit exterior gradient has divergence zero by homogeneity.
* Extracted Taylor jets match derivatives because harmonic tensors
  are symmetric and traceless. For velocities, lowering the output
  index is differentiation of a local potential.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

open Filter Set Metric
open scoped Topology ContDiff

namespace SolidHarmonic.HarmProof

open scoped FastNormed FastVector FastRealJet

/-! ## Dilation -/

public section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[expose] def radialOp (f : E → F) (R A : ℝ) : Prop :=
  ∃ L : F →L[ℝ] F, ‖L‖ ≤ A ∧ ∀ x, f (R • x) = L (f x)

theorem radialOp.jetNorm {f : E → F} {R A : ℝ} (h : radialOp f R A)
    {k : ℕ} {s r σ C : ℝ} {p : E} (hr : 0 < R) (hs : R⁻¹ * r ≤ s)
    (hb : JetBoundAt k σ s f (R⁻¹ • p) C) : JetBoundAt k σ r f p (C * A) := by
  obtain ⟨L, hL, he⟩ := h
  apply (((hb.precomp_smul (by positivity) hs).map L).congr ?_).weaken
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_right hL hb.nonneg
  · refine .of_forall fun x => ?_
    change f x = L (f (R⁻¹ • x))
    rw [← he, smul_inv_smul₀ hr.ne']

theorem radial_bound (f : E → F) (k : ℕ) {K : Set E} (hc : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (p : E), 0 < R → R⁻¹ • p ∈ K → radialOp f R A →
      JetBoundAt k 1 R f p (C * A) := by
  obtain ⟨B, hB⟩ := bcOn_of_compact (k := k) hc fun x hx =>
    (hf x hx).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  refine ⟨max 1 B, lt_max_of_lt_left one_pos, fun R A p hr hm h =>
    h.jetNorm hr (inv_mul_cancel₀ hr.ne').le ((hB _ hm).weaken (le_max_right _ _))⟩

theorem radial_clm {f : E → F →L[ℝ] G} {R A : ℝ}
    (h : ∃ (L : G →L[ℝ] G) (M : F →L[ℝ] F),
      ‖L‖ * ‖M‖ ≤ A ∧ ∀ x y, f (R • x) y = L (f x (M y))) :
    radialOp f R A := by
  obtain ⟨L, M, hLM, he⟩ := h
  have hA : 0 ≤ A := le_trans (by positivity) hLM
  refine ⟨(ContinuousLinearMap.compL ℝ F G G L).comp
    ((ContinuousLinearMap.compL ℝ F F G).flip M), ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro A
    apply (L.opNorm_comp_le (A.comp M)).trans
    apply (mul_le_mul_of_nonneg_left (A.opNorm_comp_le M) (norm_nonneg _)).trans
    rw [mul_comm ‖A‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLM (norm_nonneg _)
  · intro x
    exact ContinuousLinearMap.ext (he x)

/-! ### A dilation lemma

For the various translation operators, the fact that scaling the
argument by `R ≥ 1` is implemented by a linear map of norm at most
`R^d` gives polynomiality (given smoothness) and jet bounds in one go.
-/

structure Dilation (d : ℕ) (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  scale : ∀ R : ℝ, 1 ≤ R → radialOp f R (R ^ d)

namespace Dilation

variable [ProperSpace E] {d : ℕ} {f : E → F}

theorem bound (h : Dilation d f) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (p : E), max 1 ‖p‖ ≤ R → JetBoundAt k 1 R f p (C * R ^ d) := by
  obtain ⟨C, hC, H⟩ := radial_bound f k (isCompact_closedBall 0 1) fun _ _ => h.smooth.contDiffAt
  refine ⟨C, hC, fun R p hp => ?_⟩
  obtain ⟨hR, hp⟩ := max_le_iff.mp hp
  have hr := one_pos.trans_le hR
  refine H _ _ _ hr ?_ (h.scale R hR)
  rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hr, mul_one]

theorem high (h : Dilation d f) {k} (hk : d < k) : iteratedFDeriv ℝ k f = 0 := by
  funext x
  rw [Pi.zero_apply, ← norm_le_zero_iff]
  obtain ⟨C, hC, he⟩ := h.bound k
  apply ge_of_tendsto ((tendsto_const_nhds (x := C * k.factorial)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (max 1 ‖x‖)] with R hR
  have hr := (le_max_left ..).trans hR
  have hr₀ := one_pos.trans_le hr
  apply ((he R x hR).iter_le hr₀ le_rfl).trans
  rw [max_self, Real.rpow_one, mul_right_comm C (R ^ d)]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hr (show d + 1 ≤ k from hk))).trans_eq
  change _ = _ / R
  rw [pow_succ, mul_comm _ R, mul_div_mul_right _ _ (by positivity)]

end Dilation

theorem dilation_clm {f : E → F →L[ℝ] G} {d} (hf : ContDiff ℝ ∞ f)
    (h : ∀ R : ℝ, 1 ≤ R → ∃ (L : G →L[ℝ] G) (M : F →L[ℝ] F),
      ‖L‖ * ‖M‖ ≤ R ^ d ∧ ∀ x y, f (R • x) y = L (f x (M y))) :
    Dilation d f := ⟨hf, fun R hR => radial_clm (h R hR)⟩

/-- Operator of exterior type; `m` is the initial decay order. -/
@[expose] def InverseJet (d m : ℕ) (f : E → F) : Prop :=
  ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ x ≠ (0 : E),
    JetBoundAt k 1 ‖x‖ f x (C * (‖x‖⁻¹ ^ m * (max 1 ‖x‖⁻¹) ^ d))

theorem inverse_of_radial [ProperSpace E] {f : E → F} {d m : ℕ}
    (hf : ∀ x ≠ 0, ContDiffAt ℝ ω f x)
    (h : ∀ r : ℝ, 0 < r → radialOp f r (r⁻¹ ^ m * (max 1 r⁻¹) ^ d)) :
    InverseJet d m f := by
  intro k
  obtain ⟨C, hC, H⟩ := radial_bound f k (isCompact_sphere 0 1) fun x hx =>
    (hf x (ne_of_mem_sphere hx one_ne_zero)).of_le le_top
  refine ⟨C, hC, fun x hx => ?_⟩
  have hr := norm_pos_iff.mpr hx
  exact H _ _ _ hr (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)) (h _ hr)

open VJet

theorem radial_outer (d) (r : ℝ) (hr : 0 < r) :
    radialOp (outerL (d := d)) r (r⁻¹ ^ 3 * (max 1 r⁻¹) ^ d) := by
  refine radial_clm ⟨.id .., scaleOut r, ?_, fun x j => (outer_scaleOut j hr x).symm⟩
  refine (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
  simpa [abs_of_pos hr] using norm_scaleOut_le d r

theorem inverse_outer [Exterior] (d) : InverseJet d 3 (outerL (d := d)) :=
  inverse_of_radial (fun _ hx => contDiffAt_outerL d hx) (radial_outer d)
end

/-! ## Solid harmonics -/

section

variable {k l : ℕ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Laplacian as trace on derivatives -/

section
variable {f : R3 → F} {x : R3}

theorem iter_partialDeriv (hf : ContDiffAt ℝ ω f x) (i : Fin 3) (v : Fin k → R3) :
    iteratedFDeriv ℝ k (partialDeriv i f) x v =
      iteratedFDeriv ℝ (k + 1) f x (Fin.snoc v (unitVec i)) := by
  let L := ContinuousLinearMap.apply ℝ F (unitVec i : R3)
  rw [show partialDeriv i f = L ∘ fderiv ℝ f from rfl,
    L.iteratedFDeriv_comp_left (hf.fderiv_right le_top) le_rfl,
    iteratedFDeriv_succ_apply_right _]
  rw [Fin.init_snoc, Fin.snoc_last]
  rfl

theorem iter_coordLaplacian (hf : ContDiffAt ℝ ω f x) (v : Fin k → R3) :
    iteratedFDeriv ℝ k (coordLaplacian f) x v =
      ∑ i, iteratedFDeriv ℝ (k + 2) f x (Fin.snoc (Fin.snoc v (unitVec i)) (unitVec i)) := by
  have hp i : ContDiffAt ℝ ω (partialDeriv i f) x := contDiffAt_partialDeriv hf i le_top
  rw [show coordLaplacian f = ∑ i, partialDeriv i (partialDeriv i f) by ext y; simp [coordLaplacian],
    iteratedFDeriv_sum_apply (fun i _ => contDiffAt_partialDeriv (hp i) i le_top)]
  simp [iter_partialDeriv, hp, hf]

end

/-! ### Solid harmonic calculus -/

theorem solid_cd (m : Solid k) {n : ℕ∞ω} : ContDiff ℝ n m.eval :=
  m.tensor.contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))

theorem solid_top (m : Solid k) (x) :
    iteratedFDeriv ℝ k m.eval x = (k.factorial : ℝ) • m.tensor := by
  ext v
  rw [show m.eval = fun y => m.tensor (fun _ => y) from rfl,
    ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  change ∑ σ : Equiv.Perm (Fin k), m.tensor (v ∘ σ) = _
  simp [m.tensor_perm, Fintype.card_perm]

theorem solid_zero (m : Solid k) (h : l ≠ k) :
    iteratedFDeriv ℝ l m.eval 0 = 0 := by
  have he := congrFun (iteratedFDeriv_comp_const_smul (i := l) (2 : ℝ) (solid_cd m)) 0
  simp only [Solid.eval_smul, smul_zero] at he
  simp_rw [← smul_eq_mul, iteratedFDeriv_const_smul_apply' (solid_cd m).contDiffAt] at he
  have hne : (2 : ℝ) ^ l ≠ 2 ^ k := (pow_right_strictMono₀ (by norm_num)).injective.ne h
  exact (smul_eq_zero.mp (show ((2 : ℝ) ^ l - 2 ^ k) • iteratedFDeriv ℝ l m.eval 0 = 0
    by rw [sub_smul, he, sub_self])).resolve_left (sub_ne_zero.mpr hne)

theorem solid_high (m : Solid k) (h : k < l) :
    iteratedFDeriv ℝ l m.eval = 0 := by
  refine Dilation.high ⟨solid_cd m, fun R hR => ⟨R ^ k • .id ℝ _, ?_, m.eval_smul R⟩⟩ h
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le

theorem approx_high [CompleteSpace F] {f : R3 → F} (h : ContDiff ℝ ω f)
    (hz : iteratedFDeriv ℝ (k + 1) f = 0) (p x) :
    taylorApprox k f p x = f (p + x) :=
  taylorApprox_of_high (fun _ _ => (h.of_le le_top).contDiffAt)
    (fun _ _ => congrFun hz _)

theorem single_taylor [CompleteSpace F] {f : R3 → F} (hf : ContDiff ℝ ω f)
    (hh : ∀ x, iteratedFDeriv ℝ (k + 1) f x = 0)
    (hl : ∀ l, l ≠ k → iteratedFDeriv ℝ l f 0 = 0) (x : R3) :
    f x = (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 (fun _ => x) := by
  rw [← zero_add x, ← approx_high hf (funext hh), zero_add,
    taylorApprox, Finset.sum_eq_single k]
  · intro i _ hi; simp [hl i hi]
  · simp

theorem solid_grad (m : Solid (k + 1)) : grad m.eval = m.grad := by
  have hc := solid_cd m (n := ω)
  ext x i
  rw [grad_apply, single_taylor (k := k) (contDiff_partialDeriv hc i le_top)]
  · rw [iter_partialDeriv hc.contDiffAt, solid_top, Solid.grad_eq, Nat.factorial_succ]
    simp
    field_simp
  · intro y
    ext v
    rw [iter_partialDeriv hc.contDiffAt, solid_high _ (by omega)]
    rfl
  · intro l h
    ext v
    rw [iter_partialDeriv hc.contDiffAt, solid_zero _ (by omega)]
    rfl

theorem coordLaplacian_coeff (m : Solid k) (l : ℕ) :
    iteratedFDeriv ℝ l (coordLaplacian m.eval) 0 = 0 := by
  ext v
  rw [iter_coordLaplacian (solid_cd m).contDiffAt]
  by_cases h : l + 2 = k
  · subst k
    simp [solid_top, ← Finset.mul_sum, m.tensor_trace]
  · simp [solid_zero m h]

theorem solid_coordLaplacian (m : Solid k) (x : R3) : coordLaplacian m.eval x = 0 := by
  have hc := solid_cd m (n := ω)
  rw [single_taylor (k := k) (contDiff_coordLaplacian hc le_top) _
    (fun l _ => coordLaplacian_coeff m l)]
  · simp [coordLaplacian_coeff]
  · intro y
    ext v
    rw [iter_coordLaplacian hc.contDiffAt, solid_high _ (by omega)]
    simp

theorem solidRegular : Solid.Regular where
  harm_eval m _ := ⟨(solid_cd m).contDiffAt, Eventually.of_forall (solid_coordLaplacian m)⟩
  grad_eval := solid_grad
  deriv_eval := solid_top

/-! ### Exterior homogeneous formulas -/

variable {x : R3}

public theorem euler_homog (z : ℤ) {f : R3 → F} (hf : DifferentiableAt ℝ f x)
    (h : ∀ t : ℝ, 0 < t → f (t • x) = t ^ z • f x) :
    fderiv ℝ f x x = (z : ℝ) • f x := by
  have hd := hasDerivAt_smul (1 : ℝ) x
  have hf' : HasFDerivAt f (fderiv ℝ f x) ((1 : ℝ) • x) := by
    simpa using hf.hasFDerivAt
  apply (hf'.comp_hasDerivAt _ hd).unique
  have hd' : HasDerivAt (fun t : ℝ => t ^ z • f x) ((z : ℝ) • f x) 1 := by
    simpa using (hasDerivAt_zpow z (1 : ℝ) (Or.inl one_ne_zero)).smul_const (f x)
  exact hd'.congr_of_eventuallyEq ((lt_mem_nhds zero_lt_one).mono h)

theorem grad_rad (n : ℕ) (hx : x ≠ 0) :
    grad (fun y => ‖y‖⁻¹ ^ n) x = (-(n : ℝ) * (‖x‖⁻¹ ^ n * ‖x‖⁻¹ ^ 2)) • x := by
  have he := grad_radial hx (hasDerivAt_zpow (-n) _ (Or.inl (by simpa)))
  rw [zpow_sub₀ (by simpa)] at he
  simp only [zpow_neg, zpow_natCast, zpow_one, Int.cast_neg, Int.cast_natCast,
    ← inv_pow] at he
  rw [he]
  ring_nf

public theorem coordDivergence_identity (x : R3) : coordDivergence (fun y => y) x = 3 := by
  simp [coordDivergence, partialDeriv_id]

section
variable (m : Solid k)

local notation "w" => (fun x : R3 => ‖x‖⁻¹ ^ (2 * k + 1))
local notation "a" => (fun x : R3 => ‖x‖⁻¹ ^ 2 * m.outer x)

theorem radial_cd (n : ℕ) (hx : x ≠ 0) {k : ℕ∞ω} :
    ContDiffAt ℝ k (fun x : R3 => ‖x‖⁻¹ ^ n) x :=
  ((contDiffAt_id.norm ℝ hx).inv (by simpa)).pow n

theorem solid_outer_cd (hx : x ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n m.outer x :=
  (radial_cd (2 * k + 1) hx).mul (solid_cd m).contDiffAt

theorem outer_grad (hx : x ≠ 0) :
    grad m.outer x = w x • grad m.eval x - (2 * (k : ℝ) + 1) • a x • x := by
  have hw : DifferentiableAt ℝ w x :=
    (radial_cd _ hx).differentiableAt one_ne_zero
  nth_rw 1 [show m.outer = fun y => w y * m.eval y from rfl]
  rw [grad_mul hw ((solid_cd m).differentiable one_ne_zero x),
    grad_rad _ hx]
  simp only [Solid.outer_eq]
  push_cast
  module

theorem outer_coordLaplacian (hx : x ≠ 0) : coordLaplacian m.outer x = 0 := by
  have hw : DifferentiableAt ℝ w x :=
    (radial_cd _ hx).differentiableAt one_ne_zero
  have hm := solid_cd m (n := ω)
  have hg : DifferentiableAt ℝ (grad m.eval) x :=
    (contDiff_grad hm le_top).differentiable one_ne_zero x
  have ha : DifferentiableAt ℝ a x :=
    ((radial_cd 2 hx).mul (solid_outer_cd m hx)).differentiableAt one_ne_zero
  have he : grad m.outer =ᶠ[𝓝 x] fun y =>
      w y • grad m.eval y - (2 * (k : ℝ) + 1) • a y • y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact outer_grad m hy
  rw [← coordDivergence_grad (solid_outer_cd m hx), coordDivergence_op.congr he,
    coordDivergence_op.sub (hw.fun_smul hg) ((ha.fun_smul differentiableAt_fun_id).fun_const_smul _),
    coordDivergence_op.const_smul, coordDivergence_smul hw hg,
      coordDivergence_smul ha differentiableAt_fun_id,
    coordDivergence_grad (hm.of_le le_top).contDiffAt, solid_coordLaplacian, coordDivergence_identity,
    advect_eq_dot, grad_rad _ hx, dot_smul_right, dot_grad_real, advect_eq_fderiv]
  have heval (t : ℝ) (_ : 0 < t) : m.eval (t • x) = t ^ (k : ℤ) • m.eval x := by
    simp [Solid.eval_smul]
  have hrad (t : ℝ) (ht : 0 < t) : a (t • x) = t ^ (-((k + 3 : ℕ) : ℤ)) • a x := by
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg ht.le, m.outer_smul ht, zpow_neg, zpow_natCast,
      ← inv_pow, smul_eq_mul, mul_inv, mul_pow, show k + 3 = k + 1 + 2 by rfl, pow_add _ (k + 1)]
    ring
  rw [euler_homog _ ((hm.of_le le_top).differentiable one_ne_zero x) heval,
    euler_homog _ ha hrad]
  push_cast
  simp only [Solid.outer_eq, smul_eq_mul]
  ring

end

theorem solidExterior : Solid.Exterior where
  harm_outer m x hx :=
    ⟨solid_outer_cd m hx, (eventually_ne_nhds hx).mono fun _ hy => outer_coordLaplacian m hy⟩
  grad_outer {k} m _ hx := by
    rw [outer_grad m hx, solid_grad, Solid.outerGrad_eq,
      show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    dsimp only
    push_cast
    module

/-! ### Jets -/

attribute [local instance] solidRegular solidExterior

variable {d e : ℕ}

theorem harm_sum [IsHarmonicAt.Basic] {ι : Type} {s : Finset ι} {f : ι → R3 → F}
    (h : ∀ i ∈ s, IsHarmonicAt (f i) x) : IsHarmonicAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsHarmonicAt.const (0 : F) x
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.add (ih h.2)

theorem lower_inj : Function.Injective (Solid.lower (k := k)) := by
  intro a b h
  ext v i
  have e := DFunLike.congr_fun h (Fin.snoc v (unitVec i))
  simpa [Solid.lower_snoc, ← dot_eq_inner] using e

theorem lower_grad (k) {f : R3 → ℝ} (h : ContDiffAt ℝ ω f x) :
    Solid.lower (iteratedFDeriv ℝ k (grad f) x) = iteratedFDeriv ℝ (k + 1) f x := by
  have he : fderiv ℝ f = innerSL ℝ ∘ grad f := by
    ext y z
    simpa [dot_eq_inner] using (dot_grad_real f y z).symm
  ext v
  rw [iteratedFDeriv_succ_apply_right, he,
    ContinuousLinearMap.iteratedFDeriv_comp_left _ (contDiffAt_grad h le_top) le_rfl]
  rfl

theorem grad_potential (j : VJet d) : grad j.potential = j.eval := by
  funext x
  rw [funext j.potential_eq_sum,
    grad_op.sum (fun _ _ => (solid_cd _).differentiable one_ne_zero x), VJet.eval_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => congrFun (solid_grad _) _

theorem scalar_coeff (j : VJet d) (k : ℕ) (hk : k ≤ d) :
    iteratedFDeriv ℝ (k + 1) j.potential 0 =
      ((k + 1).factorial : ℝ) • (j ⟨k, by omega⟩).tensor := by
  rw [funext j.potential_eq_sum,
    iteratedFDeriv_sum (fun _ _ => solid_cd _), Finset.sum_apply,
    Finset.sum_eq_single (⟨k, by omega⟩ : Fin (d + 1))]
  · exact solid_top _ _
  · exact fun i _ hi => solid_zero _ (fun h => hi (Fin.ext (Nat.succ.inj h.symm)))
  · simp

theorem scalar_high (j : VJet d) {k} (h : d + 1 < k) :
    iteratedFDeriv ℝ k j.potential = 0 := by
  rw [funext j.potential_eq_sum, iteratedFDeriv_sum (fun _ _ => solid_cd _)]
  exact Finset.sum_eq_zero fun i _ => solid_high _ (by omega)

theorem outer_potential (j : VJet d) (hx : x ≠ 0) :
    grad j.outerPotential x = j.outer x := by
  rw [funext (j.outerPotential_eq_sum),
    grad_op.sum (fun _ _ => (solid_outer_cd _ hx).differentiableAt one_ne_zero),
    VJet.outer_eq_sum]
  exact Finset.sum_congr rfl fun i _ => (j i).grad_outer hx

variable [IsHarmonicAt.Basic] {f : R3 → ℝ} {p : R3}

theorem iter_stf (h : IsHarmonicAt f p) (k : ℕ) :
    iteratedFDeriv ℝ k f p ∈ solidSub k := by
  refine ⟨h.contDiffAt.iteratedFDeriv_comp_perm, ?_⟩
  match k with
  | 0 | 1 => trivial
  | k + 2 =>
    intro v
    have he : coordLaplacian f =ᶠ[𝓝 p] 0 := h.coordLaplacian_eq
    rw [← iter_coordLaplacian h.contDiffAt, (he.iteratedFDeriv ℝ _).self_of_nhds]
    simp

theorem ofScalar (d) (h : IsHarmonicAt f p) (i : Fin (d + 1)) :
    (VJet.ofScalar d f p i).tensor =
      ((i.1 + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (i.1 + 1) f p := by
  change (_ : ℝ) • (Solid.project _).tensor = _
  rw [Solid.tensor_project (iter_stf h _)]

theorem velocity_taylor_grad (d) (h : IsHarmonicAt f x) :
    VJet.taylor d (grad f) x = VJet.ofScalar d f x := by
  funext i
  exact congrArg (Solid.fromScalar (i.1 + 1)) (lower_grad i.1 h.contDiffAt)

theorem harmonic (j : VJet d) (x) : IsHarmonicAt j.potential x := by
  rw [funext j.potential_eq_sum]
  exact harm_sum fun _ _ => Solid.harm_eval _ _

theorem velocity_pot (j : VJet d) (x) : IsPotentialAt j.eval x := by
  rw [← grad_potential]
  exact (harmonic j x).grad_pot

theorem velocity [IsPotentialAt.Basic] : VJet.Regular where
  pot_eval := velocity_pot
  contDiff_evalL d :=
    contDiff_clm_apply_iff.mpr fun j => contDiff_iff_contDiffAt.mpr fun x =>
      (velocity_pot j x).contDiffAt
  high_deriv_eval j k h := by
    funext x
    rw [Pi.zero_apply]
    apply lower_inj
    rw [← grad_potential, lower_grad _ (harmonic j x).contDiffAt,
      scalar_high _ (by omega), map_zero]
    rfl
  harm_potential := harmonic
  grad_potential := grad_potential
  high_deriv_potential := scalar_high
  ofScalar_tensor d _ _ h := ofScalar d h
  taylor_grad d _ _ h := velocity_taylor_grad d h
  deriv_taylor d v p h k hk := by
    obtain ⟨f, hf, he⟩ := h.exists_harm
    apply lower_inj
    rw [← VJet.taylor_congr _ he, velocity_taylor_grad _ hf, ← grad_potential,
      lower_grad _ (harmonic _ _).contDiffAt, scalar_coeff _ k hk, ofScalar _ hf,
      smul_inv_smul₀ (by positivity),
      ← (he.iteratedFDeriv ℝ k).self_of_nhds, lower_grad _ hf.contDiffAt]
  taylor_eval j e := by
    rw [← grad_potential, velocity_taylor_grad _ (harmonic j _)]
    funext i
    apply Solid.ext
    rw [ofScalar e (harmonic j _), VJet.cut_apply]
    split
    next hi =>
      rw [scalar_coeff _ i.1 (Nat.lt_succ_iff.mp hi), inv_smul_smul₀ (by positivity)]
    next hi =>
      rw [scalar_high _ (by omega), Pi.zero_apply, smul_zero]
      rfl

theorem outer_harmonic (j : VJet d) (hx : x ≠ 0) : IsHarmonicAt j.outerPotential x := by
  rw [funext j.outerPotential_eq_sum]
  exact harm_sum fun _ _ => Solid.harm_outer _ hx

variable [IsPotentialAt.Basic]

theorem outer_pot (j : VJet d) (hx : x ≠ 0) : IsPotentialAt j.outer x := by
  apply (outer_harmonic j hx).grad_pot.congr
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (outer_potential _ hy).symm

theorem velocityExterior : VJet.Exterior where
  harm_outerPotential j _ hx := outer_harmonic j hx
  grad_outerPotential j _ hx := outer_potential j hx
  pot_outer j _ hx := outer_pot j hx
  contDiffAt_outerL d x hx := by
    apply ContDiffOn.contDiffAt _ (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx)
    exact contDiffOn_clm_apply.mpr fun j _ hy => (outer_pot j hy).contDiffAt.contDiffWithinAt

end

/-! ## Taylor approximation and translation -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : ℕ} {p : R3}

section
variable [CompleteSpace E] {f : R3 → E}

public theorem approx_tail [HarmInterior] (d : ℕ) {r s A : ℝ} (hr : 0 < r) (hsr : s ≤ 4 * r / 5)
    (hf : IsHarmonicOn f (ball p r)) (hb : ∀ y ∈ ball p r, ‖f y‖ ≤ A) {x} (hx : ‖x‖ ≤ s) :
    ‖f (p + x) - taylorApprox d f p x‖ ≤
      2 * (5 * harmC) ^ (d + 1) * A * (s / r) ^ (d + 1) := by
  have hC := harmC_pos
  have hA := (norm_nonneg _).trans (hb p (mem_ball_self hr))
  have hj : JetBoundOn (d + 1) 1 (r / 5 / harmC) f (closedBall p s) (2 * A) :=
    hf.interior_ball hb (by positivity) (by linarith) _
  have hsx := (convex_closedBall p s).segment_subset
    (mem_closedBall_self ((norm_nonneg _).trans hx))
    (show p + x ∈ closedBall p s by simpa [dist_eq_norm] using hx)
  rw [mul_right_comm 2, mul_assoc, ← mul_pow,
    show 5 * harmC * (s / r) = s / (r / 5 / harmC) by field_simp]
  apply le_trans ((hj.subset hsx).taylor_le (by positivity))
  gcongr

end

theorem iter_flip {c : R3 → E →L[ℝ] F} (hc : ContDiff ℝ ω c) (k) (x) (u) :
    (iteratedFDeriv ℝ k c x).flipLinear u = iteratedFDeriv ℝ k (fun y => c y u) x := by
  ext
  rw [iteratedFDeriv_clm_apply_const_apply hc le_top]
  rfl

section
open HPoly
set_option backward.isDefEq.respectTransparency false in
public theorem scalar_approx [VJet.Regular] (d) {f : R3 → ℝ} (hf : IsHarmonicAt f p) (x) :
    (taylor d f p).eval x = taylorApprox (d + 1) f p x := by
  change f p + (VJet.ofScalar d f p).potential x = _
  rw [taylorApprox, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ, VJet.potential_eq_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Solid.eval_eq, VJet.ofScalar_tensor d hf]
    rfl

theorem scalarExpansion [VJet.Regular] [IsHarmonicAt.Basic] [HarmInterior] :
    Expansion where
  grad_eval j := by
    funext x
    change VectorCalculus.grad (fun y => j.1 + j.2.potential y) x = j.2.eval x
    rw [grad_op.add (differentiableAt_const _)
      ((j.2.harm_potential x).contDiffAt.differentiableAt one_ne_zero), grad_op.const, zero_add,
      VJet.grad_potential]
  contDiff_evalL d := contDiff_clm_apply_iff.mpr fun _ =>
    contDiff_iff_contDiffAt.mpr fun _ => (HPoly.harm_eval _ _).contDiffAt
  eval_taylor_of_high d _ hf hz p x := by
    rw [scalar_approx _ (hf _ trivial)]
    exact approx_high (contDiff_iff_contDiffAt.mpr fun _ => (hf _ trivial).contDiffAt) hz p x
  taylor_tendsto {f p r} hr hf := by
    obtain ⟨_, hj⟩ := interiorJets hr hf
    have hC := harmC_pos
    apply ((tendstoUniformlyOn_taylorApprox hj
      (by positivity) (by field_simp; linarith)).seq_tendstoUniformlyOn _
        (tendsto_add_atTop_nat 1)).congr
    exact Eventually.of_forall fun d x _ => (scalar_approx _ (hf p (mem_ball_self hr)) x).symm

end

open VJet

public theorem scale_inv_mul (d) {r : ℝ} (hr : 1 ≤ r) :
    ‖scale (d := d) r⁻¹‖ * ‖scale (d := d) r‖ ≤ r ^ d := by
  have hr₀ := one_pos.trans_le hr
  suffices ‖scale (d := d) r⁻¹‖ ≤ 1 by
    apply (mul_le_of_le_one_left (norm_nonneg _) this).trans
    simpa [abs_of_pos hr₀, max_eq_right hr] using norm_scale_le d r
  simpa [abs_of_pos hr₀, max_eq_left (inv_le_one_of_one_le₀ hr)] using norm_scale_le d r⁻¹

section
variable [Regular] [IsPotentialAt.Basic] [IsHarmonicAt.Basic] {v : R3 → R3}

theorem velocity_approx (d) (hv : IsPotentialAt v p) (x) :
    (taylor d v p).eval x = taylorApprox d v p x := by
  have hg : ContDiff ℝ ω (taylor d v p).eval :=
    contDiff_iff_contDiffAt.mpr fun _ => (pot_eval _ _).contDiffAt
  have hz := high_deriv_eval (taylor d v p) (Nat.lt_succ_self d)
  rw [← zero_add x, ← approx_high hg hz, zero_add]
  unfold taylorApprox
  apply Finset.sum_congr rfl
  intro k hk
  rw [deriv_taylor d hv (Finset.mem_range_succ_iff.mp hk)]

theorem velocity_exact (d) (hv : IsPotentialOn v univ) (hz : iteratedFDeriv ℝ (d + 1) v = 0) (p x) :
    (taylor d v p).eval x = v (p + x) := by
  rw [velocity_approx _ (hv _ trivial)]
  exact approx_high (contDiff_iff_contDiffAt.mpr fun _ => (hv _ trivial).contDiffAt) hz p x

open Asymptotics in
public theorem velocity_little [HarmInterior] (d) (hv : IsPotentialAt v p) :
    (fun x => v (p + x) - (taylor d v p).eval x) =o[𝓝 0] (fun x => ‖x‖ ^ d) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hv.harm.eventually
  obtain ⟨_, hj⟩ := interiorJets hr (fun _ hx => h hx)
  have h := powerSeries_of_jetNorm hj (div_pos (by positivity) harmC_pos)
  simp_rw [velocity_approx _ hv]
  exact (h.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (d + 1)).trans_isLittleO
    (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self d))

end

theorem velocity_translate_eq [Regular] (p : R3) (j : VJet d) :
    translate p j = taylor d j.eval p :=
  funext fun i => congrArg (Solid.fromVelocity i) (iter_flip (contDiff_evalL d) i p j)

theorem translate_cd [Regular] (d) : ContDiff ℝ ω (translate (d := d)) := by
  apply contDiff_clm_apply_iff.mpr
  intro j
  have hj : ContDiff ℝ ω j.eval := contDiff_clm_apply_iff.mp (contDiff_evalL d) j
  simp_rw [velocity_translate_eq]
  exact contDiff_pi.mpr fun i =>
    (Solid.fromVelocity i).contDiff.comp (hj.iteratedFDeriv_right le_top)

section
variable [Regular] [IsPotentialAt.Basic] [IsHarmonicAt.Basic]

theorem velocity_translate (j : VJet d) (p x) :
    (translate p j).eval x = j.eval (p + x) := by
  rw [velocity_translate_eq]
  exact velocity_exact d (fun _ _ => j.pot_eval _) (j.high_deriv_eval (Nat.lt_succ_self d)) p x

theorem translation [HarmInterior] : Translation where
  eval_taylor_of_high d _ := velocity_exact d
  eval_translate := velocity_translate
  contDiff_translate := translate_cd
  poly_translate d := by
    apply Dilation.bound
    apply dilation_clm ((translate_cd d).of_le le_top)
    intro r hr
    refine ⟨scale r⁻¹, scale r, scale_inv_mul d hr, ?_⟩
    intro p j
    apply eval_injective
    funext x
    rw [velocity_translate, eval_scale, velocity_translate, eval_scale,
      smul_add, smul_inv_smul₀ (one_pos.trans_le hr).ne']
  taylor_tail d := by
    have hC := harmC_pos
    refine ⟨2 * (5 * harmC) ^ (d + 1), by positivity, ?_⟩
    intro v p r s A hs hsr hv hb x hx
    have hr : 0 < r := by linarith
    rw [velocity_approx _ (hv p (mem_ball_self hr))]
    exact approx_tail _ hr (by linarith) hv.harm hb (mem_closedBall_zero_iff.mp hx)

end

/-! ## Assembly of HarmTheory -/

attribute [local instance] harmBasic potBasic interiorEstimate
  solidRegular solidExterior velocity velocityExterior

public theorem theory [KernelTheory] : HarmTheory where
  harmBasic := harmBasic
  potBasic := potBasic
  interior := interiorEstimate
  principles := principles
  solidRegular := solidRegular
  solidExterior := solidExterior
  velocity := velocity
  velocityExterior := velocityExterior
  translation := translation
  expansion := scalarExpansion

end SolidHarmonic.HarmProof

end OAI.Analysis.Harmonic
