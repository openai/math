module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.LowPass

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Mollification at the rim

## First part: Inward smoothing masks

Toward the two mollifications in the payment criterion (PRS III.G2–3).
We adapt the compact cube masks from `Focus.LowPass` by translating their
supports; different shifts for donors in different spatial octants.
This part proves the support property and basic calculus of the kernels,
as well as joint regularity at scale zero (for high-precision approximation
by smooth fields). As in `Focus`, first-difference transport along rays
will implement the negative-norm gain; a border formula with a kernel
derivative will handle the box operator.

## Second part: Weighted high-pass estimates on chamber packets

The mollification (`low`) first restricts to adequately high weight,
then averages over displacements chosen to respect the spatial rim
(see first part). In the `D` norm this has bounded cost; it also gives
pointwise jet bounds at its scale. Most importantly for the
comparison waves, the difference is small in a negative norm.
We deduce the negative-norm test of `Pay` and the two-piece
splitting needed in the final saturation argument.
The second half also applies the mollification in a graph norm
on solutions, using divergence and a kernel derivative to bound
the commutator with the principal part. This is again adapted
from `Focus.LowPass`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix FilterAll Ultra.Grow Ultra.JGrow

/-! ## First part -/

section

open Filter MeasureTheory
open WJ Stab.Laser Ultra Stab.Laser.Focus
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Gauge Stab.Laser.Focus.LowPass

namespace Inhale
open SmoothBranching.Extensions

/-! ### Geometry -/

abbrev Oct := Fin 3 → Bool

def half (t : ℝ) (b : Bool) : ℝ :=
  let p := Real.smoothTransition (10000*t)
  if b then p else 1 - p

variable (σ : Oct)

/-- A smooth partition into thickened octants. -/
def patch (x : X) : ℝ := ∏ i, half (x i.succ) (σ i)

lemma unity (x : X) : ∑ σ, patch σ x = 1 := by
  refine (Fintype.prod_sum (fun i : Fin 3 => half (x i.succ))).symm.trans ?_
  simp [half]

lemma patch_sm : ContDiff ℝ ∞ (patch σ) := by
  refine contDiff_prod (fun i _ => ?_)
  have d : ContDiff ℝ ∞ (fun x : X => Real.smoothTransition (10000 * x i.succ)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i.succ))
  cases σ i
  · exact contDiff_const.sub d
  · exact d

lemma half_mag {b : Budget} {s : Hy ℝ} (hs : s ≲[b] 1) (x : Hy X) (i : Fin 4) (j : Bool) :
    Magnify b s s x 1 (fun y => half (y i) j) := by
  have h : Magnify b s s x 1 (fun y => Real.smoothTransition (10000*y i)) := by
    apply sj_transition
    · refine .of_forall (fun [_] => ?_)
      exact continuousAt_const.mul
        ((continuous_apply i).comp ((cd_zoom (n := ∞) ..).continuous)).continuousAt
    intro k
    simp only [zoom_zero, Set.mem_Icc] at k
    have a : ∀ s, factor s s i = s := by cases i using Fin.cases <;> exact fun _ => rfl
    simp only [zoom_apply, a]
    jgrow [sj_id_zero X, hs, k]
  cases j
  · change Magnify _ _ _ _ _ (fun y => 1 - Real.smoothTransition (10000*y i))
    jgrow [h]
  · exact h

lemma patch_mag {b : Budget} {s : Hy ℝ} (hs : s ≲[b] 1) (x : Hy X) :
    Magnify b s s x 1 (patch σ) := by
  unfold patch
  generalize (Finset.univ : Finset (Fin 3)) = t
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    jgrow []
  | insert i _ hi ih =>
    simp only [Finset.prod_insert hi]
    jgrow [half_mag hs x i.succ (σ i), ih]

/-- Kernel displacement is `cube + offset`. -/
def offset : X := tx 0 (fun i => if σ i then -3 else 0)

def step (y : X) := y + offset σ

lemma step_sm : ContDiff ℝ ∞ (step σ) := contDiff_id.add contDiff_const

lemma step_bound (y : X) (hy : y ∈ cube) :
    ‖step σ y‖ ≤ 2 ∧ ‖step σ y‖ ≤ 2 * step σ y 0 := by
  have a : step σ y 0 ∈ Set.Icc (1:ℝ) 2 := by
    simpa [step, offset] using hy 0 (Set.mem_univ _)
  suffices u : ‖step σ y‖ ≤ 2 from ⟨u, by linarith only [a.1, u]⟩
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  cases i using Fin.cases with
  | zero => exact ⟨(by norm_num : (-2:ℝ) ≤ 1).trans a.1, a.2⟩
  | succ i =>
    obtain ⟨l,u⟩ := hy i.succ (Set.mem_univ _)
    simp [step, offset]
    split <;> constructor <;> linarith only [l,u]

/-- Scale range for the rim-preserving supports. -/
def interval := Set.Icc (0:ℝ) 0.0001

private lemma square {z d e : ℝ} (he : e ∈ interval)
    (l : -1 ≤ z) (u : z ≤ 0.0001) (p : 1 ≤ d) (q : d ≤ 2) :
    (z + e*d)^2 ≤ (1-e) * z^2 + e * 0.001 := by
  have a : z * (z + 2*d) ≤ 0.0001 * 5 :=
    mul_le_mul u (by linarith only [q,u]) (by linarith only [l,p]) (by norm_num)
  have b : e * d^2 ≤ 0.0001 * 2^2 :=
    mul_le_mul he.2 (pow_le_pow_left₀ (zero_le_one.trans p) q _) (sq_nonneg _) (by norm_num)
  have c : z * (z + 2*d) + e*d^2 ≤ 0.001 := by linarith only [a,b]
  linarith only [mul_le_mul_of_nonneg_left c he.1]

private lemma half_square {z y e : ℝ} {b : Bool} (he : e ∈ interval)
    (hz : |z| ≤ 1) (h : half z b ≠ 0) (l : 1 ≤ y) (u : y ≤ 2) :
    (z + e*(y + if b then -3 else 0))^2 ≤ (1-e) * z^2 + e * 0.001 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine square he (abs_le.mp hz).1 ?_ l u
    by_contra! a
    exact h (sub_eq_zero.mpr
      (Real.smoothTransition.one_of_one_le (by linarith only [a])).symm)
  · simp only [↓reduceIte]
    rw [← neg_sq (z + _), neg_add, ← mul_neg, ← neg_sq z]
    refine square he (neg_le_neg (abs_le.mp hz).2) ?_ (by linarith only [u]) (by linarith only [l])
    by_contra! a
    exact h (Real.smoothTransition.zero_of_nonpos (by linarith only [a]))

lemma inward {z y : X} {r e : ℝ} (hr : 0.12 ≤ r ∧ r ≤ 0.13)
    (he : e ∈ interval) (hz : radius z ≤ r) (h : patch σ z ≠ 0) (hy : y ∈ cube) :
    radius (z + e • step σ y) ≤ r := by
  have a : radius (z + e • step σ y)^2 ≤
      (1-e) * radius z^2 + ∑ _i : Fin 3, e * 0.001 := by
    simp only [radius, rad_sq, dotProduct, ← sq]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have b : |z i.succ| ≤ 1 := (norm_le_pi_norm (sp z) i).trans ((norm_le_rad _).trans
      (hz.trans (hr.2.trans (by norm_num))))
    obtain ⟨l,u⟩ := hy i.succ (Set.mem_univ _)
    simp only [sp, step, offset, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tx_succ]
    exact half_square he b (Finset.prod_ne_zero_iff.mp h i hi) l u
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at a
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_nonneg z) hz 2)
    (show 0 ≤ 1-e by linarith only [he.2])
  have d : (0.003:ℝ) ≤ r^2 := (by norm_num : (0.003:ℝ) ≤ 0.12^2).trans
    (pow_le_pow_left₀ (by norm_num) hr.1 2)
  exact le_of_sq_le_sq (by linarith only [a,b,mul_le_mul_of_nonneg_left d he.1])
    ((by norm_num : (0:ℝ) ≤ 0.12).trans hr.1)

/-! ### Kernel calculus -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : Kernel)

def mask : Mask X :=
  ⟨cube, step σ, k.w, cube_compact, cube_unit, step_sm σ, k.sm, step_bound σ⟩

/-- Unnormalized kernel at scale e. -/
def stamp (e : ℝ) (x : X) := k.w (e⁻¹ • x - offset σ)

lemma stamp_sm (e : ℝ) : ContDiff ℝ ∞ (stamp σ k e) :=
  k.sm.comp ((contDiff_id.const_smul _).sub contDiff_const)

variable {f : X → E} {e : ℝ}

lemma stamp_loc (p : 0 < e) {x : X} (hx : stamp σ k e x ≠ 0) : ‖x‖ ≤ 2*e := by
  have a : e⁻¹ • x - offset σ ∈ cube := by_contra fun h => hx (k.off _ h)
  have b := (step_bound σ _ a).1
  rwa [step, sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p),
    mul_comm, ← div_eq_mul_inv, div_le_iff₀ p] at b

lemma stamp_cp (p : 0 < e) : HasCompactSupport (stamp σ k e) :=
  .of_support_subset_isCompact (isCompact_closedBall (0:X) (2*e))
    (fun _ hx => Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans
      (stamp_loc σ k p hx)))

lemma stamp_pd (p : 0 < e) (i : Fin 4) (x : X) :
    e • pd i (stamp σ k e) x = stamp σ (k.partialKernel i) e x := by
  change e • pd i (k.w ∘ (fun y => (e⁻¹ • id) y - offset σ)) x = _
  rw [pd_comp (k.sm.differentiable (by decide) _) ((differentiableAt_id.const_smul _).sub_const _),
    pd_sub_const, pd_const_smul, pd_id, map_smul, smul_inv_smul₀ p.ne']
  rfl

lemma av_image (p : 0 < e) (x : X) :
    (mask σ k).av e f x = (e^4)⁻¹ • ∫ y, stamp σ k e (x-y) • f y := by
  have card : Module.finrank ℝ X = 4 := (Module.finrank_pi _).trans (Fintype.card_fin _)
  rw [← integral_add_left_eq_self _ x]
  have s : |((-e) ^ Module.finrank ℝ X)⁻¹| = (e^4)⁻¹ := by
    rw [card, (by ring : (-e)^4 = e^4), abs_of_pos (by positivity)]
  rw [← s, ← Measure.integral_comp_smul, ← integral_add_right_eq_self _ (offset σ)]
  simp only [neg_smul, ← sub_eq_add_neg, sub_sub_cancel, stamp, inv_smul_smul₀ p.ne',
    add_sub_cancel_right]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    change k.w y • _ = _
    rw [k.off _ hy, zero_smul]

section
local notation "L" =>
  (ContinuousLinearMap.flip (ContinuousLinearMap.lsmul ℝ ℝ) : E →L[ℝ] ℝ →L[ℝ] E)

private lemma av_conv (p : 0 < e) :
    (mask σ k).av e f = (e^4)⁻¹ • convolution f (stamp σ k e) L volume :=
  funext (av_image σ k p)

lemma av_smooth (p : 0 < e) (hf : Continuous f) : ContDiff ℝ ∞ ((mask σ k).av e f) := by
  rw [av_conv σ k p]
  exact ((stamp_cp σ k p).contDiff_convolution_right (μ := volume) L hf.locallyIntegrable
    (stamp_sm σ k e)).const_smul (e^4)⁻¹

lemma pd_av (p : 0 < e) (hf : Continuous f) (i : Fin 4) (x : X) :
    e • pd i ((mask σ k).av e f) x = (mask σ (k.partialKernel i)).av e f x := by
  have h : LocallyIntegrable f volume := hf.locallyIntegrable
  have s : ContDiff ℝ 1 (stamp σ k e) := (stamp_sm σ k e).of_le (by decide)
  rw [av_conv σ k p, pd_const_smul, smul_comm e, av_image _ _ p, pd,
    ((stamp_cp σ k p).hasFDerivAt_convolution_right L h s x).fderiv,
    convolution_precompR_apply L h ((stamp_cp σ k p).fderiv ℝ) (s.continuous_fderiv (by decide))]
  refine congrArg _ ?_
  change e • (∫ y, pd i (stamp σ k e) (x-y) • f y) = _
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [← smul_assoc, stamp_pd σ k p])

end

lemma av_zero [CompleteSpace E] (f : X → E) : (mask σ standard).av 0 f = f := by
  funext x
  simp only [Mask.av, mask, zero_smul, sub_zero, integral_smul_const, standard_mass, one_smul]

lemma av_const_near [CompleteSpace E] (x : X) (v : E)
    (h : ∀ y ∈ cube, f (x - e • step σ y) = v) :
    (mask σ standard).av e f x = v := by
  calc
    _ = ∫ y in cube, standard.w y • v :=
      setIntegral_congr_fun cube_compact.measurableSet (fun y hy => congrArg _ (h y hy))
    _ = v := by rw [integral_smul_const, standard_mass, one_smul]

lemma av_joint {n : ℕ∞ω} (hn : n ≤ ∞) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun pair : ℝ × X => (mask σ k).av pair.1 f pair.2) := by
  have h : ContDiff ℝ n (fun z : (ℝ × X) × X =>
      k.w z.2 • f (z.1.2 - z.1.1 • step σ z.2)) :=
    ((k.sm.of_le hn).comp contDiff_snd).smul (hf.comp ((contDiff_snd.comp contDiff_fst).sub
      ((contDiff_fst.comp contDiff_fst).smul (((step_sm σ).of_le hn).comp contDiff_snd))))
  exact contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact cube_compact
    (fun _ _ => h.contDiffAt) (hn.trans_lt (by decide : ∞ < ω)).ne

lemma av_pd (hf : ContDiff ℝ 1 f) (e : ℝ) (i : Fin 4) (x : X) :
    pd i ((mask σ k).av e f) x = (mask σ k).av e (pd i f) x := by
  have h : ContDiff ℝ 1 (fun z : X × X => k.w z.2 • f (z.1 - e • step σ z.2)) :=
    ((k.sm.of_le (by decide)).comp contDiff_snd).smul
      (hf.comp (contDiff_fst.sub ((((step_sm σ).of_le (by decide)).comp contDiff_snd).const_smul e)))
  unfold Mask.av
  simp only [mask]
  rw [pd_setIntegral_compact cube_compact (fun _ _ => h.contDiffAt)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change pd i (k.w y • (f ∘ (fun z => id z - e • step σ y))) x = _
  rw [pd_const_smul, pd_comp (hf.differentiable (by decide) _)
    (differentiableAt_id.sub_const _), pd_sub_const, pd_id]
  rfl

lemma grad_cont (hf : ContDiff ℝ 1 f) : Continuous (grad f) :=
  continuous_pi fun i => (hf.pd i (by decide : 0 + 1 ≤ (1:ℕ∞ω))).continuous

lemma av_grad [CompleteSpace E] (hf : ContDiff ℝ 1 f) (e : ℝ) (x : X) :
    grad ((mask σ k).av e f) x = (mask σ k).av e (grad f) x :=
  funext fun i => (av_pd σ k hf e i x).trans
    ((mask σ k).av_map e (ContinuousLinearMap.proj i) (grad_cont hf) x)

lemma av_flux [CompleteSpace E] {g : X → Current E} (hg : ContDiff ℝ 1 g) (e : ℝ) (x : X) :
    flux ((mask σ k).av e g) x = (mask σ k).av e (flux g) x := by
  unfold flux
  rw [av_grad σ k hg, (mask σ k).av_map _ _ (grad_cont hg)]

/-! The border contribution from commuting through the kernel. -/

def seam (e : ℝ) (f : X → E) (x : X) : Current E :=
  fun i => (mask σ (standard.partialKernel i)).av e f x

lemma seam_grad (p : 0 < e) (hf : Continuous f) (x : X) :
    seam σ e f x = e • grad ((mask σ standard).av e f) x :=
  funext fun i => (pd_av σ standard p hf i x).symm

lemma seam_flux [CompleteSpace E] {g : X → Current E} (p : 0 < e) (hg : ContDiff ℝ 1 g) (x : X) :
    divFlux (seam σ e g x) = e • (mask σ standard).av e (flux g) x := by
  rw [seam_grad σ p hg.continuous, map_smul, ← av_flux σ standard hg]
  rfl

lemma seam_hess [CompleteSpace E] (p : 0 < e) (hf : ContDiff ℝ 1 f) (x : X) :
    e • hess ((mask σ standard).av e f) x = seam σ e (grad f) x := by
  rw [seam_grad σ p (grad_cont hf), ← funext (av_grad σ standard hf e)]
  have h := Mask.smooth_grad (av_smooth σ standard p hf.continuous)
  exact congrArg (e • ·) (funext fun _ => funext fun j =>
    pd_apply (h.differentiable (by decide) x) j)

lemma seam_box {I : Type} [Fintype I] {u : X → I → ℝ} {a : X → Mat 4 4}
    (p : 0 < e) (hu : ContDiff ℝ 1 u) (ha : ContDiff ℝ 1 (momentum a u))
    (m : Mat 4 4) (x : X) :
    e • boxJet m (hess ((mask σ standard).av e u) x) =
      divFlux (seam σ e (jump a u m) x) +
      e • (mask σ standard).av e (flux (momentum a u)) x := by
  classical
  let g := momentum (fun _ => m) u
  have c : Continuous g := (raise (I := I) m).continuous.comp (grad_cont hu)
  have eq : (mask σ standard).av e g =
      momentum (fun _ => m) ((mask σ standard).av e u) := by
    funext z
    unfold g momentum
    rw [av_grad σ standard hu, (mask σ standard).av_map _ _ (grad_cont hu)]
  have sub : seam σ e (jump a u m) x = seam σ e g x - seam σ e (momentum a u) x :=
    funext fun i => (mask σ (standard.partialKernel i)).av_sub e c ha.continuous x
  have sm := av_smooth σ standard p hu.continuous
  rw [sub, map_sub, seam_flux σ p ha, sub_add_cancel, seam_grad σ p c, eq, map_smul,
    ← frozen m ((sm.of_le (by decide)).contDiffAt)]
  rfl

/-! Transport current. Same construction as in `LowPass`, with shifted ray directions. -/

def pathMask (i : Fin 4) : Mask (X × ℝ) where
  s := cube ×ˢ Set.Icc 0 1
  d z := z.2 • step σ z.1
  w z := standard.w z.1 * step σ z.1 i
  cp := cube_compact.prod isCompact_Icc
  unit := by
    change (volume.prod volume) _ = _
    rw [Measure.prod_prod, cube_unit]
    norm_num
  ds := contDiff_snd.smul ((step_sm σ).comp contDiff_fst)
  ws := (standard.sm.comp contDiff_fst).mul (contDiff_pi.mp ((step_sm σ).comp contDiff_fst) i)
  bound := by
    rintro ⟨y, t⟩ ⟨hy, a, b⟩
    dsimp only at *
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    obtain ⟨u, v⟩ := step_bound σ y hy
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) b).trans u, mul_le_mul_of_nonneg_left v a⟩

section
variable [CompleteSpace E]

private lemma along_ray (hf : ContDiff ℝ ∞ f) (e : ℝ) (x y : X) :
    ∫ t in Set.Icc (0:ℝ) 1, e • fderiv ℝ f (x - e • t • y) y =
      f x - f (x - e • y) := by
  let g (t : ℝ) := x - e • t • y
  have c : Continuous g := continuous_const.sub ((continuous_id.smul
    (continuous_const (y := y))).const_smul e)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -(f (g t))) (fun t _ => ?_) ?_).trans ?_
  · have d : HasDerivAt g (-(e • y)) t := by
      simpa only [one_smul] using!
        ((((hasDerivAt_id t).smul_const y).const_smul e).const_sub x)
    have p := ((hf.differentiable (by decide) (g t)).hasFDerivAt.comp_hasDerivAt t d).neg
    rw [map_neg, neg_neg, map_smul] at p
    exact p
  · exact ((((hf.continuous_fderiv (by decide)).comp c).clm_apply
      continuous_const).const_smul e).intervalIntegrable ..
  · simp [g]; abel

lemma remainder (hf : ContDiff ℝ ∞ f) (e : ℝ) (x : X) :
    f x - (mask σ standard).av e f x = e • ∑ i, (pathMask σ i).av e (pd i f) x := by
  let s := cube ×ˢ Set.Icc (0:ℝ) 1
  let F (i : Fin 4) (z : X × ℝ) :=
    (standard.w z.1 * step σ z.1 i) • pd i f (x - e • z.2 • step σ z.1)
  have a i : IntegrableOn (F i) s (volume.prod volume) :=
    (pathMask σ i).integrable e (hf.pd i (by decide : ∞ + 1 ≤ ∞)).continuous x
  symm
  change e • ∑ i, ∫ z in s, F i z ∂volume.prod volume = _
  rw [← integral_finsetSum _ (fun i _ => a i), ← integral_smul, setIntegral_prod]
  · have h (y) : (∫ t in Set.Icc (0:ℝ) 1, e • ∑ i, F i (y, t)) =
        standard.w y • f x - standard.w y • f (x - e • step σ y) := by
      rw [← smul_sub, ← along_ray hf, ← integral_smul]
      exact integral_congr_ae (.of_forall fun t => by
        dsimp [F]; rw [smul_comm (standard.w y), fderiv_apply_eq_sum_pd, Finset.smul_sum
          (r := standard.w y)]; simp only [mul_smul])
    rw [integral_congr_ae (.of_forall h), integral_sub, integral_smul_const, standard_mass,
      one_smul]
    · rfl
    · exact (mask σ standard).integrable e (continuous_const (y := f x)) x
    · exact (mask σ standard).integrable e hf.continuous x
  · exact (integrable_finsetSum _ fun i _ => a i).smul _
end

/-- Pack the rays as a current. -/
def pipe (e : ℝ) (f : X → E) (x : X) : Current E :=
  fun i => e • (pathMask σ i).av e f x

section
variable [CompleteSpace E]

lemma pipe_flux (hf : ContDiff ℝ ∞ f) (e : ℝ) (x : X) :
    f x - (mask σ standard).av e f x = flux (pipe σ e f) x := by
  rw [remainder σ hf, flux_eq, Finset.smul_sum]
  have c : ContDiff ℝ ∞ (pipe σ e f) :=
    contDiff_pi.mpr fun i => ((pathMask σ i).smooth e hf).const_smul e
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pd_apply (c.differentiable (by decide) _)]
  change _ = pd i (e • (pathMask σ i).av e f) x
  rw [pd_const_smul, (pathMask σ i).av_pd e hf]

lemma pipe_grad (hf : ContDiff ℝ ∞ f) (e : ℝ) (x : X) :
    f x - (mask σ standard).av e f x = divFlux (pipe σ e (grad f) x) := by
  rw [remainder σ hf, Finset.smul_sum, divFlux, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = e • (pathMask σ i).av e (grad f) x i
  rw [← (pathMask σ i).av_grad e hf, ← (pathMask σ i).av_pd e hf]
  rfl

end

/-! ### Support, approximation -/

lemma samples {x : X} (h : (mask σ k).av e f x ≠ 0) :
    ∃ y ∈ cube, f (x - e • step σ y) ≠ 0 := by
  by_contra! g
  exact h ((setIntegral_congr_fun cube_compact.measurableSet (fun y hy => by
    change _ • f (x - e • step σ y) = _
    rw [g y hy, smul_zero])).trans (integral_zero ..))

lemma step_size {y : X} (he : 0 ≤ e) (hy : y ∈ cube) :
    ‖e • step σ y‖ ≤ 2*e := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he, mul_comm]
  exact mul_le_mul_of_nonneg_right (step_bound σ y hy).1 he

lemma donor {x : X} (he : 0 ≤ e) (h : (mask σ k).av e f x ≠ 0) :
    ∃ z, ‖x-z‖ ≤ 2*e ∧ f z ≠ 0 := by
  obtain ⟨y, hy, a⟩ := samples σ k h
  exact ⟨_, by rw [sub_sub_cancel]; exact step_size σ he hy, a⟩

def Rim (r : ℝ) (f : X → E) := ∀ x, f x ≠ 0 → radius x ≤ r

lemma rim_shift {r : ℝ} (hr : 0.12 ≤ r ∧ r ≤ 0.13) (he : e ∈ interval)
    (h : ∀ x, f x ≠ 0 → radius x ≤ r ∧ patch σ x ≠ 0) :
    Rim r ((mask σ k).av e f) := by
  intro x a
  obtain ⟨y, hy, p⟩ := samples σ k a
  obtain ⟨b,c⟩ := h _ p
  simpa only [sub_add_cancel] using inward σ hr he b c hy

def blend (e : ℝ) (f : X → E) (x : X) :=
  ∑ σ, (mask σ standard).av e (patch σ • f) x

lemma blend_smooth (p : 0 < e) (hf : Continuous f) : ContDiff ℝ ∞ (blend e f) :=
  ContDiff.sum (fun σ _ => av_smooth σ standard p ((patch_sm σ).continuous.smul hf))

lemma blend_joint {n : ℕ∞ω} (hn : n ≤ ∞) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun z : ℝ × X => blend z.1 f z.2) :=
  ContDiff.sum (fun σ _ => av_joint σ standard hn (((patch_sm σ).of_le hn).smul hf))

lemma blend_zero [CompleteSpace E] (f : X → E) : blend 0 f = f := by
  funext x
  simp only [blend, av_zero, Pi.smul_apply', ← Finset.sum_smul, unity, one_smul]

lemma rim_blend {r : ℝ} (hr : 0.12 ≤ r ∧ r ≤ 0.13) (he : e ∈ interval) (h : Rim r f) :
    Rim r (blend e f) := by
  intro x p
  obtain ⟨σ, _, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero p
  refine rim_shift σ standard hr he ?_ x a
  intro y q
  obtain ⟨u,v⟩ := smul_ne_zero_iff.mp q
  exact ⟨h _ v, u⟩

/-- Commutation property to preserve a time twist. -/
lemma blend_shift [CompleteSpace E] (L : E →L[ℝ] E) (t : ℝ)
    (hf : Continuous f) (h : ∀ x, f (x + tx t 0) = L (f x)) (x : X) :
    blend e f (x + tx t 0) = L (blend e f x) := by
  rw [blend, blend, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have c : Continuous (patch σ • f) := (patch_sm σ).continuous.smul hf
  have b y : patch σ (y + tx t 0) = patch σ y := by simp [patch]
  rw [← (mask σ standard).av_map e L c]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Pi.smul_apply']
  rw [add_sub_right_comm, h, b, map_smul]

/-! ### Zoomed estimates -/

private lemma zoomed (hf : Continuous f) (p : 0 < e) (x : X) (i : Fin 4) :
    pd i ((mask σ k).av e f ∘ zoom e e x) =
      (mask σ (k.partialKernel i)).av e f ∘ zoom e e x := by
  have a : factor e e i = e := by cases i using Fin.cases <;> rfl
  funext y
  rw [pd_comp ((av_smooth σ k p hf).differentiable (by decide) _)
    ((cd_zoom (n := ∞) ..).differentiable (by decide) _), pd_zoom, a, map_smul]
  exact pd_av σ k p hf i _

private lemma av_translate (e : ℝ) (x : X) :
    (mask σ k).av e f x = k.mask.av e f (x - e • offset σ) :=
  integral_congr_ae (.of_forall fun y => by
    change k.w y • f (x - e • step σ y) = k.w y • f (x - e • offset σ - e • y)
    rw [step, smul_add, add_comm, sub_add_eq_sub_sub])

variable {b : Budget} {e d A : Hy ℝ} {f : Hy (X → E)}

lemma k_sj (x : Hy X) : SmoothJetAt b 1 k.w x := by
  by_cases h : Ev (x ∈ cube)
  · exact JAt.of_compact cube_compact (fun _ _ => k.sm.contDiffAt) h
  · refine JAt.zero.congr ?_
    exact (ev_not.mpr h).mono fun q => (cube_compact.isClosed.isOpen_compl.eventually_mem q).mono
      fun y hy => k.off y hy

lemma stamp_mag (a : d ≲[b] e) (x z : Hy X) :
    Magnify b d d z 1 (fun y => stamp σ k e (x-y)) := by
  refine JAt.comp_centered
    (f := fun v => e⁻¹ • (x - zoom d d z v) - offset σ) (k_sj k _) ?_
  have r (x w z : X) : x - w - (x - z) = -(w-z) := by abel
  simp only [zoom_zero, sub_sub_sub_cancel_right, ← smul_sub, r]
  jgrow [Magnify.centered z a a]

lemma av_mag (p : Ev (0 < e)) (hf : Ev (Continuous f)) (x : Hy X)
    (h : ∀ j, ‖(mask σ j).av e f x‖ ≲[b] A) :
    Magnify b e e x A ((mask σ k).av e f) := by
  refine sj_family (fun j => (mask σ j).av e f ∘ zoom e e x) ?_ ?_ k ?_
  · exact fun j i => ⟨_, filter_all _ => zoomed σ j ¡hf ¡p x i⟩
  · intro j
    simpa only [Function.comp_apply, zoom_zero] using h j
  · exact filter_all _ => ((av_smooth σ k ¡p ¡hf).comp (cd_zoom ..)).contDiffAt

lemma av_l2 (p : Ev (0 < e)) (hf : Ev (Continuous f)) (h : f ≲g[b, L2 volume] A) (x : Hy X) :
    Magnify b e e x (A / e ^ 2) ((mask σ k).av e f) := by
  refine av_mag σ k p hf x (fun j => ?_)
  simp only [av_translate]
  exact Kernel.value _ p h _

lemma finite_major {α : Type*} [MeasurableSpace α] {μ : Hy (Measure α)}
    (m : Ev (IsFiniteMeasure μ)) :
    Major μ fun _ B => 1 ≲ √(μ.real Set.univ) * B := by
  majorize [(GBound.lunit (b := Budget.base) (p := .two) m).major] with x B h
  rw [← Budget.bound_base]
  simpa only [norm_one, OneTwo.root] using h

lemma av_sup (p : Ev (0 < e)) (hf : Ev (Continuous f)) (h : ∀ z : Hy X, ‖f z‖ ≲[b] A) (x : Hy X) :
    Magnify b e e x A ((mask σ k).av e f) := by
  refine av_mag σ k p hf x (fun j => ?_)
  let m := mask σ j
  let := m.prob
  suffices g : 1 * ‖m.av e f x‖ ≲[b] A by simpa only [one_mul] using g
  apply average
  majorize [m.weight, finite_major (.of_forall inferInstance)] with y B w q
  simp only [probReal_univ, Real.sqrt_one, one_mul] at q
  vgrow [q, w.2, h (x - e • m.d y)]

/-! ### Weight cutoff -/

def alarm (R : X → ℝ) (d : ℝ) (x : X) := Real.smoothTransition ((3 * R x)/d - 4)

/-- Cut in across the band `[d,2d]` of the weight; smooth despite
the merely Lipschitz weight. -/
def gate (R : X → ℝ) (d : ℝ) :=
  (mask (fun _ => true) standard).av (d/8) (alarm R d)

section
variable {R : X → ℝ} {d : ℝ}

lemma alarm_cont (h : Continuous R) : Continuous (alarm R d) :=
  Real.smoothTransition.continuous.comp
    (((continuous_const.mul h).div_const d).sub continuous_const)

lemma gate_smooth (h : Continuous R) (p : 0 < d) : ContDiff ℝ ∞ (gate R d) :=
  av_smooth _ _ (by positivity) (alarm_cont h)

lemma change_R (h : LipschitzWith 1 R) (x z : X) : |R x - R z| ≤ ‖x-z‖ := by
  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul, dist_eq_norm] using h.dist_le_mul x z

lemma gate_exact (h : LipschitzWith 1 R) (p : 0 < d) (x : X) :
    (R x ≤ d → gate R d x = 0) ∧ (2*d ≤ R x → gate R d x = 1) := by
  have s (y) (hy : y ∈ cube) :
      |R x - R (x - (d/8) • step (fun _ => true) y)| ≤ 2*(d/8) :=
    (change_R h _ _).trans (by rw [sub_sub_cancel]; exact step_size _ (by positivity) hy)
  constructor
  · intro k
    apply av_const_near
    intro y hy
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, div_le_iff₀ p]
    linarith only [k, (abs_le.mp (s y hy)).1, p]
  · intro k
    apply av_const_near
    intro y hy
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le, le_div_iff₀ p]
    linarith only [k, (abs_le.mp (s y hy)).2, p]

end

variable {I : Type} {c : Channel I}

lemma gate_mag (r : c.Rates) (p : Ev (0 < d)) (a : e ≲[b] d) (x : Hy X) :
    Magnify b e e x 1 (gate c.R d) := by
  have h (z : Hy X) : ‖alarm c.R d z‖ ≲[b] 1 := by
    have k : Ev (0 ≤ alarm c.R d z ∧ alarm c.R d z ≤ 1) :=
      .of_forall ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    ugrow [k]
  have q : Ev (0 < d/8) := by ugrow [p]
  have w : Ev (d/8 ≠ 0) := by ugrow [q]
  have l : e ≲[b] d/8 := by ugrow [a]
  exact (av_sup _ _ q (r.cont.mono fun g => alarm_cont g) h x).shrink w w l l

lemma gate_mag_R (r : c.Rates) (p : Ev (0 < d)) (x : Hy X) :
    Magnify b (c.R x) (c.R x) x 1 (gate c.R d) := by
  by_cases a : Ev (c.R x ≤ 2*d)
  · exact gate_mag r p (by ugrow [a, r.pos x]) x
  · apply Magnify.local_eq (u := fun _ => 1) (by jgrow [])
    filter_upwards [ev_not.mpr a, p, r.lip] with _ h p l
    exact ((l.continuous.tendsto x).eventually (lt_mem_nhds (lt_of_not_ge h))).mono
      fun y hy => (gate_exact l p y).2 hy.le

lemma buffer (r : c.Rates) (p : Ev (0 < d)) :
    ∃ b : Hy (X → ℝ), Ev (ContDiff ℝ ∞ b) ∧
      Ev (∀ x, (c.R x ≤ d → b x = 0) ∧ (2*d ≤ c.R x → b x = 1)) ∧
      ∀ x : Hy X, b x ≲ 1 :=
  ⟨gate c.R d, filter_all _ => gate_smooth ¡r.cont ¡p,
    filter_all _ => gate_exact ¡r.lip ¡p,
    fun x => by ugrow [(gate_mag_R (b := Budget.base) r p x).value]⟩

end Inhale
end

/-! ## Second part -/

open Filter MeasureTheory
open WJ Stab.Laser Ultra Stab.Laser.Focus
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Gauge Stab.Laser.Focus.LowPass Inhale

variable {I : Type} {c : Channel I}
variable {E : Type} [NormedAddCommGroup E]

/-- Ring estimate with a power of the weight. -/
abbrev Track (c : Channel I) (n : ℕ) (f : Hy (X → E)) (A : Hy ℝ) : Prop :=
  c.Rings fun x M => c.R x ^ n * ‖f x‖ ≲[c.W.sub] M * A

variable {n : ℕ} {f g : Hy (X → E)} {A B : Hy ℝ}

namespace Track

lemma zero : c.Track n (fun _ => (0:E)) A := by
  roll_maj [] with x M
  vgrow []

lemma add (h : c.Track n f A) (k : c.Track n g A) :
    c.Track n (fun x => f x + g x) A := by
  roll_maj [h, k] with x M h k
  vgrow [h, k]

lemma sub (h : c.Track n f A) (k : c.Track n g A) :
    c.Track n (fun x => f x - g x) A := by
  roll_maj [h, k] with x M h k
  vgrow [h, k]

lemma congr (h : c.Track n f A) (k : Ev (f = g)) : c.Track n g A := by
  roll_maj [h] with x M p
  have a : Ev (g x = f x) := k.mono fun q => congrFun q.symm x
  vgrow [a, p]

lemma mono (h : c.Track n f A) (k : A ≲[c.W.sub] B) : c.Track n f B := by
  roll_maj [h] with x M p
  ugrow [k, p]

lemma sum {ι : Type} [Fintype ι] {F : Hy (ι → X → E)}
    (h : ∀ i, c.Track n (F i) A) : c.Track n (fun x => ∑ i, F i x) A := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma pi {ι : Type} [Fintype ι] [Nonempty ι] {F : Hy (X → ι → E)}
    (h : ∀ i, c.Track n (fun x => F x i) A) : c.Track n F A := by
  roll_maj [Rings.forall_countable h] with x M p
  obtain ⟨i, a⟩ := peak (F x)
  ugrow [p i, a]

end Track

variable [NormedSpace ℝ E]

lemma Rates.track (r : c.Rates) {m : ℕ∞ω} {p : Hy X → Prop}
    (hf : Loc p m f) (le : c.D f ≲[c.W.sub] A) : c.Track 2 f A := by
  roll_maj [r.d_major hf] with x M k
  ugrow [k, le]

lemma energy_track :
    c.Energy f A ↔ c.Track 0 f A ∧ c.Track 1 (grad f) A := by
  simp only [Track, pow_zero, one_mul, pow_one]
  exact ⟨fun h => ⟨Major.mono h (fun _ _ => And.left), Major.mono h (fun _ _ => And.right)⟩,
    fun h => Major.and h.1 h.2⟩

lemma Short.sum {ι : Type} [Fintype ι] {F : Hy (ι → X → E)}
    (h : ∀ i, c.Short (F i) A) : c.Short (fun x => ∑ i, F i x) A := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    apply Short.direct
    roll_maj [] with x M
    vgrow []
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

/-! ### Mollification -/

namespace Inhale

/-- A small smoothing scale. Here only ordinary infinitesimal needed. -/
structure Size (c : Channel I) (e : Hy ℝ) : Prop extends c.Rates where
  pos_e : Ev (0 < e)
  small : e ≺ 1

def mult (c : Channel I) (e : Hy ℝ) (σ : Oct) : Hy (X → ℝ) :=
  fun x => patch σ x * gate c.R (10*e) x

def piece (c : Channel I) (e : Hy ℝ) (f : Hy (X → E)) (σ : Oct) : Hy (X → E) :=
  mult c e σ • f

def part (c : Channel I) (e : Hy ℝ) (f : Hy (X → E)) (σ : Oct) : Hy (X → E) :=
  (mask σ standard).av e (piece c e f σ)

def low (c : Channel I) (e : Hy ℝ) (f : Hy (X → E)) : Hy (X → E) :=
  fun x => ∑ σ, part c e f σ x

variable {e : Hy ℝ} (s : Size c e)
variable {x z : Hy X}

/-- Away from small weight. -/
abbrev High (c : Channel I) (e : Hy ℝ) (f : Hy (X → E)) :=
  ∀ x : Hy X, Active f x → Ev (10*e ≤ c.R x)

omit [NormedSpace ℝ E] in
lemma active_bound (r : c.Rates)
    (h : ∀ x : Hy X, Ev (f x ≠ 0) → Ev (A ≤ c.R x)) (a : Active f x) : Ev (A ≤ c.R x) :=
  filter_all _ => closure_minimal
    (show Function.support f ⊆ {x | A ≤ c.R x} from fun y => (¡(ev_forall.mpr
      (fun z => ev_imp.mpr (h z)))) y)
    (isClosed_le continuous_const ¡r.cont) ¡a

omit [NormedSpace ℝ E] in
lemma High.over {F : Type} [NormedAddCommGroup F] {g : Hy (X → F)}
    (h : High c e f) (r : c.Rates)
    (k : ∀ x : Hy X, ¬Active f x → Ev (g x = 0)) : High c e g :=
  fun _ => active_bound r (fun y p => h y (by_contra fun q => ev_not.mp p (k y q)))

lemma High.grad (h : High c e f) (r : c.Rates) : High c e (grad f) :=
  h.over r fun _ => quiet_grad

namespace Size
include s

lemma range_e : Ev (e ∈ interval) := by
  change Ev (0 ≤ e ∧ e ≤ 0.0001)
  ugrow [s.pos_e, s.small]

lemma pos_gate : Ev (0 < 10*e) := by ugrow [s.pos_e]

lemma mult_sm (σ : Oct) : Ev (ContDiff ℝ ∞ (mult c e σ)) :=
  filter_all _ => (patch_sm σ).mul (gate_smooth ¡s.cont ¡s.pos_gate)

lemma mult_mag (σ : Oct) (x : Hy X) :
    Magnify c.W.sub (c.R x) (c.R x) x 1 (mult c e σ) :=
  ((patch_mag σ (b := c.W.sub) (s := c.R x) (by ugrow [s.bound x]) x).mul
    (gate_mag_R s.toRates s.pos_gate x)).mono (by ugrow [])

lemma piece_comp (hf : c.Comp ∞ f) (σ : Oct) : c.Comp ∞ (piece c e f σ) :=
  hf.smul fun _ _ => (s.mult_sm σ).mono fun m => m.contDiffAt

lemma piece_track (h : c.Track n f A) (σ : Oct) :
    c.Track n (piece c e f σ) A := by
  roll_maj [h] with x M k
  change c.R x ^ n * ‖mult c e σ x • f x‖ ≲[c.W.sub] M * A
  vgrow [k, (s.mult_mag σ x).value]

lemma piece_info {σ : Oct} (h : Ev (piece c e f σ x ≠ 0)) :
    Ev (10*e ≤ c.R x) ∧ Ev (patch σ x ≠ 0) ∧ Ev (f x ≠ 0) := by
  rw [← ev_and, ← ev_and]
  filter_upwards [s.lip, s.pos_gate, h] with _ l p a
  change (patch σ x * gate c.R (10*e) x) • f x ≠ 0 at a
  obtain ⟨k, u⟩ := smul_ne_zero_iff.mp a
  obtain ⟨k, b⟩ := mul_ne_zero_iff.mp k
  exact ⟨le_of_not_gt (fun q => b ((gate_exact l p x).1 q.le)), k, u⟩

lemma piece_high (σ : Oct) : High c e (piece c e f σ) :=
  fun _ => active_bound s.toRates (fun _ a => (s.piece_info a).1)

lemma compare (high : Ev (10*e ≤ c.R z)) (d : Ev (‖x-z‖ ≤ 2*e)) :
    Ev (e ≤ c.R x) ∧ c.R x ≐ c.R z := by
  have a : Ev (e ≤ c.R x ∧ c.R x ≤ 2*c.R z ∧ c.R z ≤ 2*c.R x) := by
    filter_upwards [s.lip, high, d, s.pos_e] with _ l h d p
    obtain ⟨u, v⟩ := abs_le.mp ((change_R l x z).trans d)
    exact ⟨by linarith only [u, h, p], by linarith only [v, h, p], by linarith only [u, h, p]⟩
  ugrow [a, s.pos x, s.pos z]

omit s in
lemma time_shift (d : Ev (‖x-z‖ ≤ 2*e)) : Ev (|x 0 - z 0| ≤ 2*e) :=
  d.mono fun k => (norm_le_pi_norm (x-z) 0).trans k

lemma ahead_shift (d : Ev (‖x-z‖ ≤ 2*e)) (h : c.Ahead (z 0)) : c.Ahead (x 0) := by
  have p : Ev (0 ≤ max (-x 0) 0 ∧ max (-x 0) 0 ≤ max (-z 0) 0 + 2*e) := by
    filter_upwards [time_shift d, s.pos_e] with _ k t
    exact ⟨le_max_right .., max_le (by
      linarith only [le_max_left (-z 0) 0, (abs_le.mp k).1])
      (add_nonneg (le_max_right ..) (by positivity))⟩
  have q : Ev (|x 0| ≤ 2*e + |z 0|) :=
    (time_shift d).mono fun k => by
      simpa only [sub_add_cancel] using ((abs_add_le _ _).trans (add_le_add_left k |z 0|))
  unfold Ahead at *
  ugrow [p, q, h, s.small, s.time]

lemma part_info (hf : c.Comp ∞ f) (σ : Oct) (a : Ev (part c e f σ x ≠ 0)) :
    (Ev (radius x ≤ c.r) ∧ c.Ahead (x 0)) ∧ Ev (e ≤ c.R x) ∧
      (c.Window f (3/2) → Ev (|x 0| ≤ 2*c.T)) := by
  obtain ⟨y, t⟩ := ev_exists.mp (a.mono fun p => samples σ standard p)
  let z : Hy X := x - e • step σ y
  obtain ⟨hi, w, b⟩ := s.piece_info (x := z) t.right
  obtain ⟨r, k⟩ := hf.loc (active b)
  have d : Ev (‖x-z‖ ≤ 2*e) := by
    filter_upwards [t.left, s.pos_e] with _ y p
    rw [show x-z = e • step σ _ from sub_sub_cancel ..]
    exact step_size σ p.le y
  refine ⟨⟨?_, s.ahead_shift d k⟩, (s.compare hi d).1, fun v => ?_⟩
  · filter_upwards [s.rim, s.range_e, r, w, t.left] with _ h p q w t
    simpa only [z, sub_add_cancel] using inward σ h p q w t
  · have m : Ev (|z 0| ≤ 3/2*c.T) :=
      filter_all _ => (¡v) _ ¡(active b)
    filter_upwards [m, s.time, s.range_e, time_shift d] with _ m t p q
    have l := abs_le.mp m
    have u := abs_le.mp q
    exact abs_le.mpr ⟨by linarith only [l.1, u.1, t, p.2], by linarith only [l.2, u.2, t, p.2]⟩

lemma part_comp (hf : c.Comp ∞ f) (σ : Oct) : c.Comp ∞ (part c e f σ) :=
  s.make_comp
    ((s.piece_comp hf σ).sm.mono fun sm => (mask σ standard).smooth _ sm)
    (fun _ p => (s.part_info hf σ p).1)

lemma low_info (hf : c.Comp ∞ f) (a : Ev (low c e f x ≠ 0)) :
    (Ev (radius x ≤ c.r) ∧ c.Ahead (x 0)) ∧ Ev (e ≤ c.R x) ∧
      (c.Window f (3/2) → Ev (|x 0| ≤ 2*c.T)) := by
  have p : ∃ σ, Ev (σ ∈ Finset.univ ∧ part c e f σ x ≠ 0) := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact a.mono fun h => Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨σ, h⟩ := p
  exact s.part_info hf σ h.right

lemma parts_sm (hf : c.Comp ∞ f) : Ev (∀ σ, ContDiff ℝ ∞ (part c e f σ)) :=
  eventually_all.mpr fun σ => (s.part_comp hf σ).sm

lemma low_comp (hf : c.Comp ∞ f) : c.Comp ∞ (low c e f) :=
  s.make_comp ((s.parts_sm hf).mono fun p => ContDiff.sum (fun σ _ => p σ))
    (fun _ p => (s.low_info hf p).1)

lemma low_away (hf : c.Comp ∞ f) :
    Ev (∀ x ∈ tsupport (low c e f), e ≤ c.R x) :=
  ev_forall.mpr fun _ => ev_imp.mpr (active_bound s.toRates (fun _ a => (s.low_info hf a).2.1))

lemma low_window (hf : c.Comp ∞ f) (h : c.Window f (3/2)) : c.Window (low c e f) 2 := by
  have p : Ev (∀ x, low c e f x ≠ 0 → |x 0| ≤ 2*c.T) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun a => (s.low_info hf a).2.2 h
  filter_upwards [p] with _ p
  exact fun _ a => closure_minimal (t := {x : X | |x 0| ≤ 2*c.T}) (fun x => p x)
    (isClosed_le (continuous_apply 0).abs continuous_const) a

lemma wide_hop (d : Ev (‖x-z‖ ≤ 2*e)) (h : Ev (radius z ≤ c.r) ∧ c.Ahead (z 0)) :
    c.Local 0.3 x := by
  refine ⟨?_, s.ahead_shift d h.2⟩
  filter_upwards [d, h.1, s.rim, s.range_e] with _ d r q p
  linarith only [radius_dist x z, d, r, q.2, p.2]

lemma pipe_wide (hf : c.Comp ∞ f) (σ : Oct) : c.Wide ∞ (pipe σ e f) := by
  apply s.make
  · exact hf.sm.mono fun a =>
      contDiff_pi.mpr fun i => ((pathMask σ i).smooth _ a).const_smul e
  intro x a
  obtain ⟨i, p⟩ := peak (pipe σ e f x)
  have t : Ev ((pathMask σ i).av e f x ≠ 0) :=
    filter_all _ => (smul_ne_zero_iff.mp
      (norm_pos_iff.mp ((norm_pos_iff.mpr ¡a).trans_le ¡p))).2
  obtain ⟨z, d, u⟩ := (pathMask σ i).samples s.pos_e t
  exact s.wide_hop d.1 (hf.loc u)

/-! ### Propagation, via shifted majorants on product space -/

section
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasureSpace T]
  [OpensMeasurableSpace T] (m : Mask T)

lemma rings {g : Hy (X → X → E)} {p : Hy X → Prop}
    (h : c.Rings fun z M => ∀ x : Hy X, p x → Ev (‖x-z‖ ≤ 2*e) →
      (Ev (g x z ≠ 0) → Ev (10*e ≤ c.R z)) ∧
        c.R z ^ n * ‖g x z‖ ≲[c.W.sub] M * A) :
    c.Rings fun x M => p x → c.R x ^ n * ‖m.av e (g x) x‖ ≲[c.W.sub] M * A := by
  let := m.prob
  have k := major_slice (major_mp h
    (.of_forall (shift_mp (volume.restrict m.s) (m.ds.continuous.const_smul e).measurable)))
    (.of_forall inferInstance) (.of_forall inferInstance)
  majorize [k] with x M t
  intro a
  apply average
  majorize [t, m.weight] with y B q w
  have d := (m.hop s.pos_e x w.1).1
  obtain ⟨hi, v⟩ := q x a d
  dsimp only at hi v
  by_cases h : Ev (g x (x - e • m.d y) = 0)
  · vgrow [h]
  have cmp := (s.compare (hi (ev_not.mpr h)) d).2
  vgrow [v, w.2, cmp, cmp.1.pow n, s.pos x, s.pos (x - e • m.d y)]

lemma push (hi : High c e f) (h : c.Track n f A) : c.Track n (m.av e f) A := by
  have k := s.rings m (g := fun _ => f) (p := fun _ => True) (n := n) (A := A) (by
    roll_maj [h] with z M t
    exact fun _ _ _ => ⟨fun a => hi _ (active a), t⟩)
  roll_maj [k] with x M t
  exact t trivial

end

lemma pipe_track (hi : High c e f) (h : c.Track n f A) (σ : Oct) :
    c.Track n (pipe σ e f) (e*A) := by
  apply Track.pi
  intro i
  roll_maj [s.push (pathMask σ i) hi h] with x M t
  unfold pipe
  vgrow [t]

lemma part_track (h : c.Track n f A) (σ : Oct) :
    c.Track n (part c e f σ) A :=
  s.push (mask σ standard) (s.piece_high σ) (s.piece_track h σ)

lemma low_track (h : c.Track n f A) : c.Track n (low c e f) A :=
  Track.sum (F := fun σ => part c e f σ) (s.part_track h)

lemma d_low (hf : c.Comp ∞ f) : c.D (low c e f) ≲[c.W.sub] c.D f :=
  s.d_of (s.low_track (s.track hf (by ugrow [])))

lemma d_high (hf : c.Comp ∞ f) : c.D (f - low c e f) ≲[c.W.sub] c.D f :=
  let a : c.Track 2 f (c.D f) := s.track hf (by ugrow [])
  s.d_of (a.sub (s.low_track a))

lemma discard (h : c.Track n f A) :
    c.Track (n+1) (fun x => f x - ∑ σ, piece c e f σ x) (e*A) := by
  roll_maj [h] with x M a
  simp only [piece, mult, Pi.smul_apply', ← Finset.sum_smul, ← Finset.sum_mul, unity, one_mul,
    pow_succ]
  by_cases k : Ev (2*(10*e) ≤ c.R x)
  · have z : Ev (f x - gate c.R (10*e) x • f x = 0) := by
      filter_upwards [k, s.lip, s.pos_gate] with _ k l p
      rw [(gate_exact l p x).2 k, one_smul, sub_self]
    vgrow [z]
  · have d := (ev_not.mpr k).mono fun q => lt_of_not_ge q
    vgrow [d, a, s.pos x, (gate_mag_R (b := c.W.sub) s.toRates s.pos_gate x).value]

lemma short_high [CompleteSpace E] (hf : c.Comp ∞ f) (gap : e * c.D f ≺₀[c.W.sub] A) :
    c.Short (f - low c e f) A := by
  have h : c.Track 2 f (c.D f) := s.track hf (by ugrow [])
  have d : c.Short (fun x => f x - ∑ σ, piece c e f σ x) A := by
    apply Short.direct
    roll_maj [s.discard h] with x M p
    rw [show (2:ℕ)+1 = 3 from rfl] at p
    ugrow [p, gap]
  have p (σ : Oct) : c.Short (fun x => piece c e f σ x - part c e f σ x) A := by
    have m := s.piece_comp hf σ
    refine Short.congr (Short.of_flux (s.pipe_wide m σ).one ?_) ?_
    · roll_maj [s.pipe_track (s.piece_high σ) (s.piece_track h σ) σ] with x M p
      ugrow [p, gap]
    · exact m.sm.mono fun a => funext fun x => (pipe_flux σ a e x).symm
  refine (d.add (Short.sum (F := fun σ x => piece c e f σ x - part c e f σ x) p)).congr ?_
  exact .of_forall (fun [_] => funext fun x => by
    rw [Finset.sum_sub_distrib, sub_add_sub_cancel]
    rfl)

/-! ### Pointwise estimates -/

lemma part_mag (hf : c.Comp ∞ f) (le : c.D f ≲[c.W.sub] 1) (σ : Oct) (x : Hy X) :
    Magnify c.W.sub e e x ((e^3)⁻¹) (part c e f σ) := by
  have h : piece c e f σ ≲g[c.W.sub, L2 volume] e⁻¹ := by
    apply gbound_major_two.mpr
    majorize [s.piece_track (s.track hf le) σ] with z M p
    by_cases t : Active (piece c e f σ) z
    · ugrow [p, s.piece_high σ z t, s.pos_e, s.pos z, s.bound z]
    · vgrow [hush t]
  exact (av_l2 σ standard s.pos_e ((s.piece_comp hf σ).sm.mono fun t => t.continuous)
    h x).mono (by ugrow [])

lemma low_mag (hf : c.Comp ∞ f) (le : c.D f ≲[c.W.sub] 1) (x : Hy X) :
    Magnify c.W.sub e e x ((e^3)⁻¹) (low c e f) :=
  JAt.sum (f := fun σ y => part c e f σ (zoom e e x y)) (fun σ _ => s.part_mag hf le σ x)

/-! ### Testing -/

lemma part_miss (small : e ≺[c.W.sub] 1) (big : c.W.K⁻¹ ≺[c.W.sub] e)
    (miss : c.Misses f) (σ : Oct) (x : Hy X) :
    ‖part c e f σ x‖ ≺[c.W.poly] 1 := by
  let b : Hy (X → ℝ) := fun y => stamp σ standard e (x-y) * mult c e σ y
  have t := miss (2*e) (by ugrow [s.pos_e]) (by ugrow [big]) (by ugrow [small]) x b
  have g : ‖∫ y, b y • f y‖ ≺[c.W.poly] 1 := by
    apply t
    · exact (s.mult_sm σ).mono fun p =>
        ((stamp_sm σ standard e).comp (contDiff_const.sub contDiff_id)).mul p
    · filter_upwards [s.pos_e] with _ p
      intro y hy
      refine closure_minimal (t := {y | ‖y-x‖ ≤ 2*e}) (fun z hz => ?_)
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const) hy
      exact (norm_sub_rev z x).le.trans (stamp_loc σ standard p (mul_ne_zero_iff.mp hz).1)
    · intro z
      unfold b mult
      have h : 2*e ≲[c.W.sub] e := by ugrow []
      have p : 2*e ≲[c.W.sub] 1 := by ugrow [small]
      have q : 2*e ≲[c.W.sub] 10*e := by ugrow []
      jgrow [stamp_mag σ standard h x z, patch_mag σ p z, gate_mag s.toRates s.pos_gate q z]
  have eq : Ev (part c e f σ x = (e^4)⁻¹ • ∫ y, b y • f y) := by
    filter_upwards [s.pos_e] with _ p
    rw [part, av_image σ standard p]
    simp only [piece, Pi.smul_apply', b, mul_smul]
  vgrow [eq, g, big, c.W.K_poly, c.W.sub_le]

end Size
end Inhale

/-- On the region of interest we can count ordinary pointwise bounds
in the unweighted L² majorant calculus. -/
lemma yard_unit (c : Channel I) :
    Major volume fun (x : Hy X) M => ‖x‖ ≲[c.W.sub] 1 → 1 ≲[c.W.sub] M := by
  let F (x : X) := (1 + ‖x‖) ^ (-(5:ℝ))
  have i : Integrable F :=
    integrable_one_add_norm (by rw [Module.finrank_pi, Fintype.card_fin]; norm_num)
  have h : F ≲g[c.W.sub, L1 volume] 1 :=
    GBound.lof_integral (.of_forall i.norm) (by ugrow [])
  majorize [h.major1] with x M p k
  unfold F at p
  ugrow [p, k]

lemma point_size {x : Hy X} (t : x 0 ≲[c.W.sub] 1) (u : radius x ≲[c.W.sub] 1) :
    ‖x‖ ≲[c.W.sub] 1 := by
  have q : Ev (‖x‖ ≤ ‖x 0‖ + radius x) :=
    .of_forall (fun [_] => by
      conv_lhs => rw [← tx_sp x, norm_tx]
      exact max_le (le_add_of_nonneg_right (radius_nonneg _))
        ((norm_le_rad _).trans (le_add_of_nonneg_left (norm_nonneg _))))
  ugrow [q, t, u]

lemma Rates.local_size (r : c.Rates) {x : Hy X} (h : c.Local c.r x) : ‖x‖ ≲[c.W.sub] 1 :=
  point_size h.2.1 (by ugrow [h.1, r.rim, Ev.of_forall (radius_nonneg x)])

lemma Short.of_negl (r : c.Rates) (hf : c.Comp ∞ f)
    (h : ∀ x : Hy X, ‖f x‖ ≺[c.W.poly] 1) : c.Short f (c.W.a^3) := by
  apply Short.direct
  majorize [c.yard_unit] with x M w
  by_cases a : Active f x
  · ugrow [w (r.local_size (hf.loc a)), r.pos x, r.bound x, h x, c.W.sub_le, c.W.a_poly]
  · vgrow [hush a]

lemma Rates.short_test [CompleteSpace E] (r : c.Rates) (hf : c.Comp ∞ f)
    (le : c.D f ≺[c.W.sub] c.W.a⁻¹) (miss : c.Misses f) : c.Short f (c.W.a^3) := by
  let e : Hy ℝ := c.W.a^4 / √(c.W.a + c.W.a * c.D f)
  have h : Ev (0 < e) ∧ e ≺[c.W.sub] 1 ∧ c.W.K⁻¹ ≺[c.W.sub] e ∧
      e * c.D f ≺₀[c.W.sub] c.W.a^3 := by
    unfold e
    ugrow [le, c.W.a_pow, c.W.a_pos, c.W.a_sub, c.D_nonneg f]
  obtain ⟨p, q, t, g⟩ := h
  have s : Size c e := ⟨r, p, by ugrow [q]⟩
  have u : c.Short (low c e f) (c.W.a^3) :=
    Short.sum (F := fun σ => part c e f σ) (fun σ =>
      Short.of_negl r (s.part_comp hf σ) (s.part_miss q t miss σ))
  exact ((s.short_high hf g).add u).congr (.of_forall (fun [_] => funext fun _ => sub_add_cancel ..))

/-- Source split: after removing a slow part there is an adequate saving in
the negative norm. Quantitative in an intermediate saving, to be chosen
sufficiently weak at finite orders before final saturation. -/
lemma Rates.split [CompleteSpace E] (r : c.Rates) {s : Hy ℝ} (ss : c.Saving s)
    (hf : c.Comp ∞ f) (le : c.D f ≲[c.W.sub] 1) :
    ∃ g : Hy (X → E), c.Comp ∞ g ∧ c.D (f - g) ≲[c.W.sub] 1 ∧ c.Short (f - g) (s^8) ∧
      ∀ x : Hy X, Magnify c.W.sub (s^9) (s^9) x (((s^9)^3)⁻¹) g := by
  have t : Size c (s^9) := ⟨r, by ugrow [ss.pos], by ugrow [ss.small]⟩
  exact ⟨_, t.low_comp hf, (t.d_high hf).trans le, t.short_high hf (by ugrow [le, ss.small]),
    t.low_mag hf le⟩

/-! ### Localized energy and wave bounds -/

variable [Fintype I]
local notation "U" => (I → ℝ)
local notation "Field" => Hy (X → I → ℝ)

structure Profile (c : Channel I) (u : Field) (x : Hy X) (A : Hy ℝ) : Prop where
  val : ‖u x‖ ≲[c.W.sub] A
  slope : c.R x * ‖grad u x‖ ≲[c.W.sub] A
  box : c.R x ^ 2 * ‖boxJet (c.Q x).a (hess u x)‖ ≲[c.W.sub] A

variable {x : Hy X} {u : Hy (X → I → ℝ)}

namespace Profile

lemma quiet (h : ¬Active u x) : c.Profile u x A := by
  have q : Ev (boxJet (c.Q x).a (hess u x) = 0) := (Yard.quiet_hess h).mono fun t => by
    rw [t, ← boxJetL_apply, map_zero]
  constructor <;> vgrow [hush h, quiet_grad h, q]

lemma of_wave (m : c.Mild) (hx : Ev (radius x ≤ c.r))
    (v : ‖u x‖ ≲[c.W.sub] A) (d : c.R x * ‖grad u x‖ ≲[c.W.sub] A)
    (w : c.R x ^ 2 * ‖wc c.Q u x‖ ≲[c.W.sub] A) : c.Profile u x A := by
  refine ⟨v, d, ?_⟩
  have q : Ev (boxJet (c.Q x).a (hess u x) = -wc c.Q u x -
      (advect (c.Q x).b (grad u x) + FCalc.mulVec (c.Q x).c (u x))) :=
    .of_forall (fun [_] => by
      rw [wc, LC.resid, neg_neg]
      exact (add_sub_cancel_right ..).symm)
  vgrow [q, v, d, w, m.lower x hx]

lemma wave (p : c.Profile u x A) (m : c.Mild) (hx : Ev (radius x ≤ c.r)) :
    c.R x ^ 2 * ‖wc c.Q u x‖ ≲[c.W.sub] A := by
  change c.R x ^ 2 * ‖-(boxJet (c.Q x).a (hess u x) +
    (advect (c.Q x).b (grad u x) + FCalc.mulVec (c.Q x).c (u x)))‖ ≲[c.W.sub] A
  vgrow [p.val, p.slope, p.box, m.lower x hx]

lemma mul (p : c.Profile u x A) (r : c.Rates) (m : c.Mild)
    (hx : Ev (radius x ≤ c.r)) (sm : Ev (ContDiffAt ℝ 2 u x)) {b : Hy (X → ℝ)}
    (k : Magnify c.W.sub (c.R x) (c.R x) x 1 b) : c.Profile (b • u) x A := by
  have ne := (r.pos x).mono fun t => t.ne'
  have d := (k.grad ne ne (by ugrow [])).value
  have h := (k.hess ne ne (by ugrow [])).value
  have t : Ev (ContDiffAt ℝ 2 b x) := (k.cd ne ne).mono fun g => g.of_le (by decide)
  constructor
  · simp only [Pi.smul_apply']
    vgrow [p.val, k.value]
  · have q : Ev (grad (b • u) x = b x • grad u x + FCalc.outer (grad b x) (u x)) :=
      filter_all _ => grad_smul ((¡t).differentiableAt (by decide))
        ((¡sm).differentiableAt (by decide))
    vgrow [q, p.val, p.slope, k.value, d, ne]
  · let w : Hy (Hess U) := hess (b • u) x - b x • hess u x
    have a : c.R x ^ 2 * ‖w‖ ≲[c.W.sub] A := by
      obtain ⟨i, f⟩ := peak w
      obtain ⟨j, g⟩ := peak (w i)
      have q : Ev (w i j = hess b x i j • u x + grad b x j • grad u x i +
          grad b x i • grad u x j) := by
        filter_upwards [t, sm] with _ t s
        change hess (b • u) x i j - b x • hess u x i j = _
        rw [hess_smul t s, ← add_assoc, add_sub_cancel_right]
      vgrow [q, p.val, p.slope, f, g, d, h, ne]
    have q : Ev (boxJet (c.Q x).a (hess (b • u) x) =
        boxJetL U (c.Q x).a w + b x • boxJet (c.Q x).a (hess u x)) :=
      .of_forall (fun [_] => by
        simp only [w, ← boxJetL_apply, map_sub, map_smul, sub_add_cancel])
    vgrow [q, a, m.a x hx, k.value, p.box]

end Profile

abbrev Graph (c : Channel I) (u : Field) (A : Hy ℝ) : Prop :=
  c.Rings fun x M => c.Profile u x (M*A)

lemma Graph.energy (g : c.Graph u A) : c.Energy u A := by
  roll_maj [g] with x M p
  exact ⟨p.val, p.slope⟩

lemma Graph.wave (g : c.Graph u A) (r : c.Rates) (m : c.Mild) (hu : c.Comp ∞ u) :
    c.D (wc c.Q u) ≲[c.W.sub] A := by
  apply r.d_of
  roll_maj [g] with x M p
  by_cases a : Active u x
  · exact p.wave m (hu.loc a).1
  · vgrow [quiet_wc a c.Q]

lemma Graph.of (r : c.Rates) (m : c.Mild) (hu : c.Comp ∞ u) (en : c.Energy u A)
    (le : c.D (wc c.Q u) ≲[c.W.sub] A) : c.Graph u A := by
  have hw := wave0 (m.regularQ.mono fun t => t.continuous) hu
  roll_maj [en, r.track hw le] with x M k w
  by_cases a : Active u x
  · exact Profile.of_wave m (hu.loc a).1 k.1 k.2 w
  · exact Profile.quiet a

namespace Inhale.Size

variable {e : Hy ℝ} (s : Size c e) (m : c.Mild)
include s m

lemma piece_graph (hu : c.Comp ∞ u) (g : c.Graph u A) (σ : Oct) :
    c.Graph (piece c e u σ) A := by
  roll_maj [g] with x M p
  by_cases a : Active (piece c e u σ) x
  · exact p.mul s.toRates m ((s.piece_comp hu σ).loc a).1 (hu.cd2 x) (s.mult_mag σ x)
  · exact Profile.quiet a

/-- X cost of the shift (on a high-weight piece). -/
lemma piece_change (hu : c.Comp ∞ u) (g : c.Graph u A) (σ : Oct) :
    c.Track 1 (fun x => piece c e u σ x - part c e u σ x) (e*A) := by
  have h := (energy_track.mp (s.piece_graph m hu g σ).energy).2
  roll_maj [s.pipe_track ((s.piece_high σ).grad s.toRates) h σ] with x M p
  have q : Ev (piece c e u σ x - part c e u σ x =
      divFlux (pipe σ e (grad (piece c e u σ)) x)) :=
    filter_all _ => pipe_grad σ ¡(s.piece_comp hu σ).sm e x
  vgrow [q, p]

lemma low_change (hu : c.Comp ∞ u) (g : c.Graph u A) :
    c.Xn (low c e u - u) ≲[c.W.sub] e*A := by
  apply s.x_of
  have h := Track.sum (F := fun σ x => piece c e u σ x - part c e u σ x)
    (s.piece_change m hu g)
  have k : c.Track 1 (fun x => u x - low c e u x) (e*A) :=
    ((s.discard (energy_track.mp g.energy).1).add h).congr
      (.of_forall (fun [_] => funext fun _ => by
        rw [Finset.sum_sub_distrib, sub_add_sub_cancel]; rfl))
  roll_maj [k] with x M p
  have q : Ev (‖(low c e u - u) x‖ = ‖u x - low c e u x‖) := .of_forall (norm_sub_rev ..)
  ugrow [p, q]

lemma part_grad (hu : c.Comp ∞ u) (g : c.Graph u A) (σ : Oct) :
    c.Track 1 (grad (part c e u σ)) A :=
  (s.push (mask σ standard) ((s.piece_high σ).grad s.toRates)
    (energy_track.mp (s.piece_graph m hu g σ).energy).2).congr
    (filter_all _ => (funext ((mask σ standard).av_grad _ ¡(s.piece_comp hu σ).sm)).symm)

lemma part_hess (hu : c.Comp ∞ u) (g : c.Graph u A) (σ : Oct) :
    c.Track 1 (fun x => e • hess (part c e u σ) x) A := by
  have h : c.Track 1 (seam σ e (grad (piece c e u σ))) A :=
    Track.pi fun i => s.push (mask σ (standard.partialKernel i))
      ((s.piece_high σ).grad s.toRates) (energy_track.mp (s.piece_graph m hu g σ).energy).2
  exact h.congr (filter_all _ => (funext (seam_hess σ ¡s.pos_e
    ((¡(s.piece_comp hu σ).sm).of_le (by decide)))).symm)

end Inhale.Size

/-! ### Commuting the principal part

We estimate the box with the **slow** principal coefficient on the
smoothed field. Freeze this coefficient at the target, apply the seam
formula, and exploit both control of the divergence of the momentum
and relative Lipschitz control on the coefficients.
-/

private lemma rim_conv {z x y : X} {r : ℝ} (hz : radius z ≤ r) (hx : radius x ≤ r)
    (hy : y ∈ segment ℝ z x) : radius y ≤ r := by
  obtain ⟨a, b, p, q, h, rfl⟩ := hy
  rw [radius, sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg p, abs_of_nonneg q]
  exact (add_le_add (mul_le_mul_of_nonneg_left hz p) (mul_le_mul_of_nonneg_left hx q)).trans
    (by rw [← add_mul, h, one_mul])

private lemma diff_segment {f : X → E} (h : ContDiff ℝ 1 f) (z x : X) :
    ∃ y ∈ segment ℝ z x, ‖f x - f z‖ ≤ 4 * ‖grad f y‖ * ‖x-z‖ := by
  have cp : IsCompact (segment ℝ z x) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨y, a, p⟩ := cp.exists_isMaxOn ⟨_, left_mem_segment ..⟩
    (h.continuous_fderiv (by decide)).norm.continuousOn
  have b : ‖fderiv ℝ f y‖ ≤ 4 * ‖grad f y‖ := by
    refine (norm_fderiv_le_sum_pd f y).trans ?_
    simpa using! Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      norm_le_pi_norm (grad f y) i
  exact ⟨y, a, (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => h.differentiable (by decide) y)
    (fun _ hy => (p hy).trans b) (left_mem_segment ..) (right_mem_segment ..)⟩

namespace Inhale.Size

variable {e : Hy ℝ} (s : Size c e) (m : c.Mild)
local notation "Qmat" => (fun y => LC.a (Channel.Q c y))
include m

lemma mat_reg : Ev (ContDiff ℝ 1 Qmat) := m.regularQ.mono fun k => k.fst

lemma mom_reg (hu : c.Comp ∞ u) : Ev (ContDiff ℝ 1 (momentum Qmat u)) :=
  filter_all _ => ((Focus.raise (I := I)).contDiff.comp ¡(mat_reg m)).clm_apply
    ((Mask.smooth_grad ¡hu.sm).of_le (by decide))

lemma mom_div (hu : c.Comp ∞ u) (g : c.Graph u A) :
    c.Track 2 (flux (momentum Qmat u)) A := by
  classical
  roll_maj [g] with x M p
  by_cases a : Active u x
  · have q : Ev (flux (momentum Qmat u) x =
        boxJet (c.Q x).a (hess u x) + advect (divPrincipal I (grad Qmat x)) (grad u x)) :=
      filter_all _ => flux_momentum ((¡(mat_reg m)).differentiable (by decide) x) ¡(hu.cd2 x)
    vgrow [q, p.box, p.slope, m.grad x (hu.loc a).1]
  · vgrow [flux_off Qmat a]

include s

lemma variation (gap : c.W.a^5 ≲[c.W.sub] e)
    {z : Hy X} (hz : Ev (radius z ≤ c.r)) (hx : Ev (radius x ≤ c.r))
    (hi : Ev (10*e ≤ c.R z)) (d : Ev (‖x-z‖ ≤ 2*e)) :
    c.R z * ‖(c.Q₀ x).a - (c.Q z).a‖ ≲[c.W.sub] e := by
  obtain ⟨y, t⟩ := ev_exists.mp ((mat_reg m).mono fun a => diff_segment a z x)
  have hy : Ev (radius y ≤ c.r) := filter_all _ => rim_conv ¡hz ¡hx ¡t.left
  have b : Ev (‖y-z‖ ≤ 2*e) := by
    filter_upwards [d, t.left] with _ d l
    have w := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ l)
    rw [dist_comm z, dist_eq_norm, dist_eq_norm] at w
    exact w.trans d
  have q : Ev ((c.Q₀ x).a - (c.Q z).a = (c.Q x).a - (c.Q z).a -
      ((c.Q x).a - (c.Q₀ x).a)) :=
    .of_forall (fun [_] => by abel)
  vgrow [q, t.right, d, (s.compare hi d).2, (s.compare hi b).2, m.grad y hy, m.contrast x hx, gap]

lemma seam_bound (gap : c.W.a^5 ≲[c.W.sub] e) (hu : c.Comp ∞ u)
    (hi : High c e u) (en : c.Energy u A) (σ : Oct) :
    c.Rings fun x M => Ev (radius x ≤ c.r) →
      c.R x ^ 2 * ‖seam σ e (jump Qmat u (c.Q₀ x).a) x‖ ≲[c.W.sub] M * (e*A) := by
  have t (i : Fin 4) : c.Rings fun x M => Ev (radius x ≤ c.r) →
      c.R x ^ 2 * ‖seam σ e (jump Qmat u (c.Q₀ x).a) x i‖ ≲[c.W.sub] M * (e*A) := by
    refine s.rings (mask σ (standard.partialKernel i)) (g := fun x => jump Qmat u (c.Q₀ x).a)
      (p := fun x => Ev (radius x ≤ c.r)) (n := 2) (A := e*A) ?_
    roll_maj [en] with z M p
    intro x hx d
    by_cases a : Active u z
    · refine ⟨fun _ => hi z a, ?_⟩
      simp only [jump_eq]
      vgrow [p.2, s.variation m gap (hu.loc a).1 hx (hi z a) d]
    · have q : Ev (jump Qmat u (c.Q₀ x).a z = 0) := by
        filter_upwards [quiet_grad a] with _ g; rw [jump_eq, g, map_zero]
      exact ⟨fun h => (ev_not.mp h q).elim, by vgrow [q]⟩
  roll_maj [Rings.forall_countable t] with x M p
  intro hx
  obtain ⟨i, k⟩ := peak (seam σ e (jump Qmat u (c.Q₀ x).a) x)
  ugrow [k, p i hx]

lemma box_pass (gap : c.W.a^5 ≲[c.W.sub] e) (hu : c.Comp ∞ u)
    (hi : High c e u) (g : c.Graph u A) (σ : Oct)
    (loc : c.Comp ∞ ((mask σ standard).av e u)) :
    c.Track 2 (fun x => boxJet (c.Q₀ x).a (hess ((mask σ standard).av e u) x)) A := by
  have t := s.push (mask σ standard) (hi.over s.toRates (fun _ => flux_off Qmat)) (mom_div m hu g)
  roll_maj [t, s.seam_bound m gap hu hi g.energy σ] with x M p k
  by_cases a : Active ((mask σ standard).av e u) x
  · have q : Ev (e • boxJet (c.Q₀ x).a (hess ((mask σ standard).av e u) x) =
        divFlux (seam σ e (jump Qmat u (c.Q₀ x).a) x) +
        e • (mask σ standard).av e (flux (momentum Qmat u)) x) :=
      filter_all _ => seam_box σ ¡s.pos_e ((¡hu.sm).of_le (by decide)) ¡(mom_reg m hu) _ x
    vgrow [q, p, k (loc.loc a).1, s.pos_e]
  · have q : Ev (boxJet (c.Q₀ x).a (hess ((mask σ standard).av e u) x) = 0) :=
      (Yard.quiet_hess a).mono fun t => by rw [t, ← boxJetL_apply, map_zero]
    vgrow [q]

end Inhale.Size

section

variable {ι : Type} {t : Finset ι} {y : X} {F : ι → X → E}

lemma gradhess_sum (h : ∀ i ∈ t, ContDiffAt ℝ 2 (F i) y) :
    grad (fun x => ∑ i ∈ t, F i x) y = ∑ i ∈ t, grad (F i) y ∧
      hess (fun x => ∑ i ∈ t, F i x) y = ∑ i ∈ t, hess (F i) y := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨grad_const .., congrArg Prod.snd j2_zero⟩
  | insert i t hi ih =>
    have k j (hj : j ∈ t) := h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [← (ih k).1, ← (ih k).2]
    have q := j2_add (h i (Finset.mem_insert_self ..)) (ContDiffAt.sum k)
    exact ⟨congrArg (fun z => z.1.2) q, congrArg Prod.snd q⟩

end

namespace Inhale.Size

variable {e : Hy ℝ} (s : Size c e) (m : c.Mild)
include s m

lemma low_energy (hu : c.Comp ∞ u) (g : c.Graph u A) :
    c.Energy (low c e u) A := by
  refine energy_track.mpr ⟨s.low_track (energy_track.mp g.energy).1, ?_⟩
  exact (Track.sum (F := fun σ => grad (part c e u σ)) (s.part_grad m hu g)).congr
    (filter_all _ => funext fun _ => (gradhess_sum (fun σ _ =>
      (((¡(s.parts_sm hu)) σ).of_le (by decide)).contDiffAt)).1.symm)

omit m in
lemma low_hess_eq (hu : c.Comp ∞ u) :
    Ev (∀ x, hess (low c e u) x = ∑ σ, hess (part c e u σ) x) :=
  filter_all _ => fun _ => (gradhess_sum (fun σ _ =>
    (((¡(s.parts_sm hu)) σ).of_le (by decide)).contDiffAt)).2

lemma low_hess (hu : c.Comp ∞ u) (g : c.Graph u A) :
    c.Track 1 (fun x => e • hess (low c e u) x) A := by
  refine (Track.sum (F := fun σ x => e • hess (part c e u σ) x)
    (s.part_hess m hu g)).congr ?_
  filter_upwards [s.low_hess_eq hu] with _ t
  funext x
  rw [t, Finset.smul_sum]

lemma low_box (gap : c.W.a^5 ≲[c.W.sub] e) (hu : c.Comp ∞ u) (g : c.Graph u A) :
    c.Track 2 (fun x => boxJet (c.Q₀ x).a (hess (low c e u) x)) A := by
  refine (Track.sum (F := fun σ x => boxJet (c.Q₀ x).a (hess (part c e u σ) x))
    (fun σ => s.box_pass m gap (s.piece_comp hu σ) (s.piece_high σ)
      (s.piece_graph m hu g σ) σ (s.part_comp hu σ))).congr ?_
  filter_upwards [s.low_hess_eq hu] with _ t
  funext x
  simp only [t x, ← boxJetL_apply, map_sum]

end Inhale.Size

lemma Rates.melt (r : c.Rates) (m : c.Mild) {s : Hy ℝ} (hu : c.Comp ∞ u)
    (v : c.Window u (3/2)) (en : c.Energy u 1) (k : c.Xn u ≲[c.W.sub] s^8)
    (le : c.D (wc c.Q u) ≲[c.W.sub] 1) :
    ∃ w : Field, c.Liquid s u w := by
  have g := Graph.of r m hu en le
  have t : Size c (h c.W) :=
    ⟨r, by unfold h; ugrow [c.W.a_pos], by unfold h; ugrow [c.W.a_pos, c.W.a_sub]⟩
  have gap : c.W.a^5 ≲[c.W.sub] h c.W := by unfold h; ugrow [c.W.a_pos, c.W.a_sub]
  have d : c.D u ≲[c.W.sub] 1 := by
    apply r.d_of
    roll_maj [en] with x M p
    ugrow [p, r.bound x]
  refine ⟨_, t.low_comp hu, t.low_window hu v, t.low_away hu,
    by simpa only [mul_one] using t.low_change m hu g,
    ⟨_, by unfold h; ugrow [c.W.a_poly, c.W.a_pos], t.low_mag hu d⟩, ?_⟩
  have b : c.Track 1 u (s^8) := by
    roll_maj [r.x_major hu] with x M p
    ugrow [p, k]
  roll_maj [t.low_energy m hu g, t.low_hess m hu g, t.low_box m gap hu g, t.low_track b]
    with x M p a b f
  vgrow [p, a, b, f]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel
