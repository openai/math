module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Equations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Lab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Exactness of angular computations

Here we show the projections to truncated angular sections in our
coefficients are exact: the moments (`moment0_apply` etc.;
`eval_tensor` for the stress calculation) and the differential
operators (`gr_apply` etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sphere Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed Tempo

open MeasureTheory
open scoped Real

variable {m : ℕ}

/-! ## Vertical rotations -/

def pullV (R : CMat 2 2) : CV 2 →L[ℂ] CV 2 :=
  Rᵀ.mulVecLin.toContinuousLinearMap

def pullT (R : CMat 2 2) : CMat 2 2 →L[ℂ] CMat 2 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => Rᵀ * T * R
    map_add' := by intros; rw [mul_add, add_mul]
    map_smul' := by intros; rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }

theorem pullV_apply (R : CMat 2 2) (x) : pullV R x = Rᵀ *ᵥ x := rfl

theorem pullT_apply (R : CMat 2 2) (T) : pullT R T = Rᵀ * T * R := rfl

theorem tf_pull {R : CMat 2 2} (h : Rᵀ * R = 1) (T) :
    tf (pullT R T) = pullT R (tf T) := by
  rw [tf_apply, tf_apply, map_sub, map_smul, pullT_apply, pullT_apply, Matrix.mul_one, h,
      trace_mul_cycle, (mul_eq_one_comm.mp h), Matrix.one_mul]

theorem trace_tf (T) : (tf T).trace = 0 := by
  rw [tf_apply, trace_sub, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat,
      smul_eq_mul, div_mul_cancel₀ _ (by norm_num), sub_self]

theorem symm_tf {T : CMat 2 2} (h : T.IsSymm) : (tf T).IsSymm := by
  rw [tf_apply]
  exact h.sub (isSymm_one.smul _)

theorem exists_phase {g h : SO} (e : SO.ang g = SO.ang h) :
    ∃ s, g * SO.phase s = h := by
  let w := SO.rel g h *ᵥ ax 1
  have hw : rad w = 1 := by
    rw [ortho_rad _ (SO.ortho_rel e), rad_ax_abs, abs_one]
  refine ⟨polarArg w, SO.eq_of_ang_col ((SO.phase_ang ..).trans e) ?_⟩
  have col (k : SO) : k.1.col 0 = SO.up k *ᵥ ax 1 := by rw [SO.up_ax, one_smul]
  have he := polarW_arg w
  rw [hw, polarW] at he
  rw [col, col, SO.phase_up, ← mulVec_mulVec, he]
  dsimp only [w]
  rw [mulVec_mulVec, SO.up_mul_rel e]

theorem phase_periodic : Function.Periodic SO.phase (2 * π) := by
  intro t
  rw [SO.phase_add, two_mul, SO.phase_add, SO.phase_pi_sq, mul_one]

def rot (s : ℝ) := complexMat (SO.rot2 s)

theorem rot_add (s t : ℝ) : rot (s+t) = rot s * rot t := by
  have h := congrArg SO.up (show (1:SO) * SO.phase (s+t) = ((1:SO) * SO.phase s) * SO.phase t by
    rw [SO.phase_add, mul_assoc])
  rw [SO.phase_up, SO.phase_up, SO.phase_up, Matrix.mul_assoc] at h
  have h' := congrArg ((SO.up 1)ᵀ * ·) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, SO.down_mul_up,
    Matrix.one_mul, Matrix.one_mul] at h'
  unfold rot
  rw [h', complexMat_mul]

theorem ortho_rot (s : ℝ) : (rot s)ᵀ * rot s = 1 := by
  rw [rot, ← rel_phase 1]
  exact ortho_rel (SO.phase_ang ..).symm

theorem rot_periodic : Function.Periodic rot (2 * π) := by
  intro t
  simp only [rot, ← rel_phase 1, phase_periodic t]

theorem dir_dot (t : ℝ) : dir t ⬝ᵥ dir t = 1 :=
  (congrArg (fun X : CMat 2 2 => X 0 0) (ortho_rot t))

theorem dir_periodic : Function.Periodic dir (2 * π) :=
  rot_periodic.comp (fun R => R.col 0)

theorem dir_rotate (s t : ℝ) : pullV (rot s) (dir (s+t)) = dir t := by
  rw [pullV_apply]
  change ((rot s)ᵀ * rot (s+t)).col 0 = _
  rw [rot_add, ← Matrix.mul_assoc, ortho_rot, Matrix.one_mul]
  rfl

theorem quad_apply (t : ℝ) :
    quad t = vecMulVec (dir t) (dir t) - ((1/2:ℂ)) • 1 := by
  rw [quad, tf_apply, trace_vecMulVec, dir_dot]

theorem quad_periodic : Function.Periodic quad (2 * π) :=
  dir_periodic.comp (fun v => tf (vecMulVec v v))

theorem quad_rotate (s t : ℝ) : pullT (rot s) (quad (s+t)) = quad t := by
  rw [quad, ← tf_pull (ortho_rot _), pullT_apply, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, ← pullV_apply, dir_rotate]
  rfl

theorem quad_symm (t : ℝ) : (quad t).IsSymm :=
  symm_tf (transpose_vecMulVec ..)

theorem quad_trace (t : ℝ) : (quad t).trace = 0 := trace_tf _

/-! ## Moments -/

private theorem integral_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (s : ℝ) :
    ∫ t in Ioc (-π) π, f (s+t) = ∫ t in Ioc (-π) π, f t := by
  have le : -π ≤ π := (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  rw [← intervalIntegral.integral_of_le le, ← intervalIntegral.integral_of_le le,
      intervalIntegral.integral_comp_add_left]
  have e := hf.intervalIntegral_add_eq (s + -π) (-π)
  rwa [add_assoc, show -π + 2 * π = π by ring] at e

theorem map_poly {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    {u : SO → E} (h : APoly m u) : APoly m (fun g => L (u g)) :=
  h.map (L.restrictScalars ℝ).toLinearMap

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {w : ℝ → E}

theorem poly_moment (hw : Continuous w) (u : Gas m) :
    APoly m (fun g => moment hw g u) :=
  map_poly ((π:ℂ)⁻¹ • ContinuousLinearMap.id ℂ E)
    (IsPoly.integral (Eventually.of_forall fun t =>
        map_poly ((ContinuousLinearMap.id ℂ ℂ).smulRight (w t)) (u.poly.rot_right (SO.phase t)))
      (fun g => moment_integrable hw u g))

theorem rotate_moment [CompleteSpace E] (hw : Continuous w)
    (hp : Function.Periodic w (2 * π)) (u : Gas m) (g : SO) (s : ℝ)
    (L : E →L[ℂ] E) (h : ∀ t, L (w (s+t)) = w t) :
    L (moment hw g u) = moment hw (g * SO.phase s) u := by
  have hp' : Function.Periodic (fun t => L (u (g * SO.phase t) • w t)) (2 * π) :=
    fun t => by simp only [hp t, phase_periodic t]
  rw [moment_apply, moment_apply, map_smul,
      ← L.integral_comp_comm (moment_integrable hw u g), ← integral_shift hp' s]
  simp only [map_smul, h, SO.phase_add, mul_assoc]

end

theorem moment0_apply (u : Gas m) (g : SO) :
    moment0 u g = (π:ℂ)⁻¹ • ∫ t in Ioc (-π) π, u (g * SO.phase t) := by
  let hw := continuous_const (X := ℝ) (y := (1:ℂ))
  calc
    _ = moment hw g u := Angular.pick_apply (poly_moment hw u) (by
      intro g h e
      obtain ⟨s, rfl⟩ := exists_phase e
      exact rotate_moment hw (fun _ => rfl) u g s (.id ℂ ℂ) (fun _ => rfl)) g
    _ = _ := by simp only [moment_apply, smul_eq_mul, mul_one]

theorem moment1_apply (u : Gas m) (g : SO) :
    moment1 u g =
      (π:ℂ)⁻¹ • ∫ t in Ioc (-π) π, u (g * SO.phase t) • dir t :=
  Angular.pick_apply (poly_moment continuous_dir u) (by
    intro g h e
    obtain ⟨s, rfl⟩ := exists_phase e
    rw [rel_phase]
    exact rotate_moment continuous_dir dir_periodic u g s (pullV (rot s)) (dir_rotate s)) g

def trn : CMat 2 2 →L[ℂ] CMat 2 2 :=
  (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap.toContinuousLinearMap

theorem moment2_apply (u : Gas m) (g : SO) :
    moment2 u g =
      (π:ℂ)⁻¹ • ∫ t in Ioc (-π) π, u (g * SO.phase t) • quad t :=
  Angular.pick_apply (poly_moment continuous_quad u) (by
    have fixed (g : SO) (L : CMat 2 2 →L[ℂ] CMat 2 2) (h : ∀ t, L (quad t) = quad t) :
        L (moment continuous_quad g u) = moment continuous_quad g u := by
      have e := rotate_moment continuous_quad quad_periodic u g 0 L (fun t => by rw [zero_add, h])
      rwa [SO.phase_zero, mul_one] at e
    refine ⟨fun g => fixed g trn quad_symm, fun g => ?_, ?_⟩
    · change (moment continuous_quad g u).trace = 0
      rw [← fixed g tf (fun t => by rw [tf_apply, quad_trace, zero_div, zero_smul, sub_zero]),
          trace_tf]
    · intro g h e
      obtain ⟨s, rfl⟩ := exists_phase e
      rw [rel_phase]
      exact rotate_moment continuous_quad quad_periodic u g s (pullT (rot s)) (quad_rotate s)) g

/-! ## Fiberwise stress -/

/-- Covector in panel frame. -/
def kCov (r : Ray) (t : ℝ) : CV 4 := cprepend (-r.2.2) (-r.2.1) (dir t)

/-- Time basis covector. -/
def dsCov : CV 4 := cprepend 1 0 0

/-- Pointwise tensor before fiber integration. -/
def stressKernel (r : Ray) (t : ℝ) (b c : ℂ) : CMat 4 4 :=
  b • vecMulVec (kCov r t) (kCov r t) +
    c • (vecMulVec dsCov (kCov r t) + vecMulVec (kCov r t) dsCov)

theorem cprepend_s {E : Type} (x y : E) (v) : cprepend x y v 0 = x := rfl

theorem cprepend_y {E : Type} (x y : E) (v) : cprepend x y v 1 = y := rfl

theorem cprepend_a {E : Type} (x y : E) (v) (i : Fin 2) :
    cprepend x y v i.succ.succ = v i := rfl

private def parts (i e : ℂ) (t : ℝ) (b c : ℂ) : Slots :=
  (((i^2) • b, i • (e • b - c), -i • (b • dir t)),
    ((1/2:ℂ) • b, (e^2) • b - (2*e) • c, -e • (b • dir t) + c • dir t),
    b • quad t)

private theorem kernel_eq (r : Ray) (t : ℝ) (b c : ℂ) :
    stressKernel r t b c = joinL (parts r.2.1 r.2.2 t b c) := by
  rw [joinL_apply]
  apply Matrix.ext
  intro i j
  cases i using ef_cases <;> cases j using ef_cases <;>
    simp only [stressKernel, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, kCov, dsCov,
      cprepend_s, cprepend_y, cprepend_a, Pi.zero_apply,
      join_ss, join_sy, join_sa, join_ys, join_yy, join_ya, join_as, join_ay, join_aa,
      parts, quad_apply, Pi.add_apply, Pi.smul_apply, Matrix.sub_apply, smul_eq_mul] <;>
      ring

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

private def Arc (x : E) (f : ℝ → E) : Prop :=
  Continuous f ∧ x = (π:ℂ)⁻¹ • ∫ t in Ioc (-π) π, f t

variable {x y : E} {f g : ℝ → E}

private theorem Arc.integrable (h : Arc x f) :
    IntegrableOn f (Ioc (-π) π) :=
  h.1.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem Arc.add (h : Arc x f) (h' : Arc y g) :
    Arc (x+y) (fun t => f t + g t) :=
  ⟨h.1.add h'.1, by rw [integral_add h.integrable h'.integrable, h.2, h'.2, smul_add]⟩

private theorem Arc.sub (h : Arc x f) (h' : Arc y g) :
    Arc (x-y) (fun t => f t - g t) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.integrable h'.integrable, h.2, h'.2, smul_sub]⟩

private theorem Arc.smul (c : ℂ) (h : Arc x f) :
    Arc (c • x) (fun t => c • f t) :=
  ⟨continuous_const.smul h.1, by rw [integral_smul, h.2, smul_comm]⟩

variable [CompleteSpace E] [CompleteSpace F]

private theorem Arc.map (L : E →L[ℂ] F) (h : Arc x f) :
    Arc (L x) (fun t => L (f t)) :=
  ⟨L.continuous.comp h.1,
    by rw [L.integral_comp_comm h.integrable, h.2, map_smul]⟩

private theorem Arc.pair {z : F} {p : ℝ → F} (h : Arc x f) (h' : Arc z p) :
    Arc (x,z) (fun t => (f t, p t)) :=
  ⟨h.1.prodMk h'.1, by rw [integral_pair h.integrable h'.integrable, h.2, h'.2]; rfl⟩

end

open Formula

private theorem arc_tensor (r : Ray) (β γ : Gas m) (g : SO) :
    Arc (Source.eval g (tensor 1 r β γ))
      (fun t => stressKernel r t (β (g * SO.phase t)) (γ (g * SO.phase t))) := by
  have a (u : Gas m) : Arc (moment0 u g) (fun t => u (g * SO.phase t)) :=
    ⟨continuous_phase_read u g, moment0_apply ..⟩
  have b (u : Gas m) : Arc (moment1 u g) (fun t => u (g * SO.phase t) • dir t) :=
    ⟨(a u).1.smul continuous_dir, moment1_apply ..⟩
  have c : Arc (moment2 β g) (fun t => β (g * SO.phase t) • quad t) :=
    ⟨(a β).1.smul continuous_quad, moment2_apply ..⟩
  simp only [Source.eval_apply, ← joinL_apply, kernel_eq]
  apply Arc.map
  simp only [Data.eval_apply, tensor, one_mul, Angular.add_apply, Angular.sub_apply,
    Angular.smul_apply, parts]
  exact .pair
    (.pair (.smul _ (a β)) (.pair (.smul _ (.sub (.smul _ (a β)) (a γ))) (.smul _ (b β))))
    (.pair
      (.pair (.smul _ (a β))
        (.pair (.sub (.smul _ (a β)) (.smul _ (a γ))) (.add (.smul _ (b β)) (b γ))))
      c)

theorem cont_kernel (r : Ray) (β γ : Gas m) (g : SO) :
    Continuous (fun t => stressKernel r t (β (g * SO.phase t)) (γ (g * SO.phase t))) :=
  (arc_tensor ..).1

theorem eval_tensor (r : Ray) (β γ : Gas m) (g : SO) :
    Source.eval g (tensor 1 r β γ) =
      (π:ℂ)⁻¹ • ∫ t in Ioc (-π) π, stressKernel r t (β (g * SO.phase t)) (γ (g * SO.phase t)) :=
  (arc_tensor ..).2

/-! ## Relative rotations of stereographic charts -/

section

variable {g h : SO} (e : SO.ang g = SO.ang h)
include e

theorem param_spin (x : V 2) : SO.param g (SO.rel g h *ᵥ x) = SO.param h x := by
  rw [SO.param_eq, SO.param_eq, ← mulVec_smul, sph.param, sph.param, SO.mulVec_snoc,
    SO.mulVec_snoc, sph.factor, ortho_dot _ (SO.ortho_rel e), mulVec_smul,
    mulVec_mulVec, SO.up_mul_rel e, e, ← mulVec_smul]
  rfl

theorem up_spin (x : V 2) :
    SO.up (g * SO.r (SO.rel g h *ᵥ x)) * SO.rel g h = SO.up (h * SO.r x) := by
  let L := matCL _ _ (SO.rel g h)
  have he : SO.param g ∘ L = SO.param h := funext (param_spin e)
  have d := congrArg (fun f => fderiv ℝ f x) he
  change fderiv ℝ _ x = _ at d
  rw [fderiv_comp x ((SO.contDiff_param g).differentiable one_ne_zero _) L.differentiableAt,
    L.fderiv] at d
  have c : SO.c (L x) = SO.c x := by
    rw [SO.c_eq, SO.c_eq, matCL_apply, ortho_dot _ (SO.ortho_rel e)]
  apply Matrix.ext_of_mulVec_single
  intro i
  have d' := DFunLike.congr_fun d (Pi.single i 1)
  rw [ContinuousLinearMap.comp_apply, SO.fderiv_param, SO.fderiv_param, c] at d'
  rw [← mulVec_mulVec]
  exact smul_right_injective _ (SO.c_pos x).ne' d'

theorem rel_spin (x : V 2) :
    rel (g * SO.r (SO.rel g h *ᵥ x)) (h * SO.r x) = rel g h := by
  rw [rel, SO.rel, ← up_spin e, ← Matrix.mul_assoc, SO.down_mul_up, Matrix.one_mul]
  rfl

end

/-! ## Tensoriality

At stereographic center, partials to any order transform tensorially.
We establish this for the first two orders. To handle the various
contractions we develop a little tensor algebra.
-/

namespace RotationTensor

open Angular (D DD)
open ContinuousLinearMap (pi)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Frame transformation law for an `E`-valued quantity. -/
abbrev Action (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  CMat 2 2 → E →L[ℂ] E

/-- Add a covariant index. -/
def index (L : Action E) : Action (Fin 2 → E) := fun R =>
  pi fun i => ∑ j, (R j i) • (L R).comp (.proj j)

theorem index_apply (L : Action E) (R T i) :
    index L R T i = ∑ j, (R j i) • (L R (T j)) := by
  simp only [index, ContinuousLinearMap.pi_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

variable {L : Action E}

structure Good (m : ℕ) (L : Action E) (f : SO → E) : Prop where
  poly : APoly m f
  law : ∀ {g h : SO}, SO.ang g = SO.ang h → L (rel g h) (f g) = f h

theorem Good.add {u v} (hu : Good m L u) (hv : Good m L v) :
    Good m L (fun g => u g + v g) :=
  ⟨hu.poly.add hv.poly, fun e => by rw [map_add, hu.law e, hv.law e]⟩

theorem Good.sub {u v} (hu : Good m L u) (hv : Good m L v) :
    Good m L (fun g => u g - v g) :=
  ⟨hu.poly.sub hv.poly, fun e => by rw [map_sub, hu.law e, hv.law e]⟩

theorem Good.map {K : Action F} {u} (hu : Good m L u) (P : E →L[ℂ] F)
    (h : ∀ {R : CMat 2 2}, Rᵀ * R = 1 → ∀ x, P (L R x) = K R (P x)) :
    Good m K (fun g => P (u g)) :=
  ⟨map_poly P hu.poly, fun e => by rw [← h (ortho_rel e), hu.law e]⟩

theorem Good.smul (c : ℂ) {u} (hu : Good m L u) :
    Good m L (fun g => c • u g) :=
  hu.map (K := L) (c • ContinuousLinearMap.id ℂ E) (fun {_} _ x => (map_smul (L _) c x).symm)

theorem index2_apply (L : Action E) (R T i j) :
    index (index L) R T i j = ∑ k, ∑ l, (R k i * R l j) • (L R (T k l)) := by
  simp only [index_apply, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]

def flip : (Fin 2 → Fin 2 → E) →L[ℂ] (Fin 2 → Fin 2 → E) :=
  pi fun i => pi fun j => (ContinuousLinearMap.proj i : (Fin 2 → E) →L[ℂ] E).comp (.proj j)

theorem flip_apply (x : Fin 2 → Fin 2 → E) (i j) : flip x i j = x j i := rfl

theorem flip_index (R T) :
    flip (index (index L) R T) = index (index L) R (flip T) := by
  funext i j
  rw [flip_apply, index2_apply, index2_apply, Finset.sum_comm]
  simp only [flip_apply, mul_comm]

theorem Good.flip {u} (hu : Good m (index (index L)) u) :
    Good m (index (index L)) (fun g i j => u g j i) :=
  hu.map RotationTensor.flip (fun _ => flip_index _)

theorem Good.flip23 {u} (hu : Good m (index (index (index L))) u) :
    Good m (index (index (index L))) (fun g i j k => u g i k j) := by
  let P : (Fin 2 → Fin 2 → Fin 2 → E) →L[ℂ] _ :=
    pi fun i => RotationTensor.flip.comp (.proj i)
  refine hu.map (K := index (index (index L))) P ?_
  intro R _ x
  funext i
  change RotationTensor.flip (index (index (index L)) R x i) = _
  rw [index_apply, map_sum, index_apply]
  simp only [map_smul, flip_index]
  rfl

def contract : (Fin 2 → Fin 2 → E) →L[ℂ] E :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin 2 → E) →L[ℂ] E).comp (.proj i)

theorem contract_apply (T : Fin 2 → Fin 2 → E) : contract T = ∑ i, T i i := by
  rw [contract, _root_.sum_apply]; rfl

theorem contract_index {R : CMat 2 2} (h : Rᵀ * R = 1) (T) :
    contract (index (index L) R T) = L R (contract T) := by
  have o (i j) : ∑ k, R i k * R j k = (1 : CMat 2 2) i j :=
    congrArg (fun M : CMat 2 2 => M i j) (mul_eq_one_comm.mp h)
  simp only [contract_apply, index2_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, o, Matrix.one_apply]

theorem Good.contract {u} (hu : Good m (index (index L)) u) :
    Good m L (fun g => ∑ i, u g i i) := by
  simp only [← contract_apply]
  exact hu.map RotationTensor.contract contract_index

def Local (L : Action E) (u : SO → V 2 → E) : Prop :=
  ∀ ⦃g h : SO⦄, SO.ang g = SO.ang h → ∀ x,
    L (rel g h) (u g (SO.rel g h *ᵥ x)) = u h x

theorem Local.center {u} (hu : Local L u) {g h : SO} (e : SO.ang g = SO.ang h) :
    L (rel g h) (u g 0) = u h 0 := by
  simpa only [mulVec_zero] using hu e 0

theorem Local.diff {u} (hu : Local L u) (d : ∀ g, Differentiable ℝ (u g)) :
    Local (index L) (fun g x i => pd i (u g) x) := by
  intro g h e x
  let A := (L (rel g h)).restrictScalars ℝ
  let B := matCL _ _ (SO.rel g h)
  have eq : u h = A ∘ (u g ∘ B) := (funext (hu e)).symm
  funext i
  simp only [index_apply]
  conv_rhs => rw [pd]
  rw [eq, fderiv_comp x A.differentiableAt
    ((d g _).comp x B.differentiableAt), fderiv_comp x (d g _) B.differentiableAt,
    A.fderiv, B.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_sum_pd, map_sum]
  simp only [map_smul, B, matCL_apply, mulVec_single_one, col_apply, rel,
    complexMat_apply, Complex.coe_smul]
  rfl

section
variable {b : Fiber} {K : Action b.E} {u : Angular b m}

theorem Good.local_read (hu : Good m K u) : Local K (Angular.read u) := by
  intro g h e x
  rw [← rel_spin e x]
  exact hu.law (param_spin e x)

theorem Good.first (hu : Good m K u) :
    Good m (index K) (fun g i => D g i u) :=
  ⟨IsPoly.pi (u.poly_D), fun e => (hu.local_read.diff u.d_read).center e⟩

theorem Good.second (hu : Good m K u) :
    Good m (index (index K)) (fun g i j => DD g i j u) := by
  refine ⟨IsPoly.pi fun i => IsPoly.pi (u.poly_DD i), ?_⟩
  intro g h e
  have d := (hu.local_read.diff u.d_read).diff
    (fun g => differentiable_pi.mpr (u.d_pd g))
  have eq (g : SO) (i : Fin 2) :
      pd i (fun x j => pd j (Angular.read u g) x) 0 = (fun j => DD g i j u) :=
    pd_pi (fun j => u.d_pd g j 0)
  simpa only [eq] using d.center e

end

/-- Scalar frame action. -/
def base : Action ℂ := fun _ => .id ℂ ℂ

abbrev oneForm := index base

abbrev rankTwo := index oneForm

theorem oneForm_apply (R x) : oneForm R x = Rᵀ *ᵥ x := by
  funext i
  exact index_apply base R x i

theorem rankTwo_apply (R : CMat 2 2) (T : CMat 2 2) :
    rankTwo R T = Rᵀ * T * R := by
  funext i j
  erw [index_apply, Matrix.mul_assoc, mul_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oneForm_apply,
    mulVec_transpose, transpose_apply]
  rfl

theorem scalar (u : Scalar m) : Good m base u :=
  ⟨u.poly, fun e => u.frame e⟩

theorem vec (u : Vec m) : Good m oneForm u :=
  ⟨u.poly, fun e => (oneForm_apply ..).trans (u.frame e)⟩

theorem tensor (u : TF m) : Good m rankTwo u :=
  ⟨u.poly, fun e => (rankTwo_apply ..).trans (u.frame e)⟩

theorem Good.pick0 {u} (hu : Good m base u) (g : SO) :
    Angular.pick scalarFiber m u g = u g :=
  Angular.pick_apply (b := scalarFiber) hu.poly (fun _ _ e => hu.law e) g

theorem Good.pick1 {u} (hu : Good m oneForm u) (g : SO) :
    Angular.pick vecFiber m u g = u g :=
  Angular.pick_apply (b := vecFiber) hu.poly (fun _ _ e => (oneForm_apply ..).symm.trans (hu.law e)) g

theorem Good.pick2 {u : SO → CMat 2 2} (hu : Good m rankTwo u)
    (hs : ∀ g, (u g).IsSymm) (g : SO) :
    Angular.pick tfFiber m (fun i => tf (u i)) g = tf (u g) := by
  refine Angular.pick_apply (b := tfFiber) (map_poly tf hu.poly)
    ⟨fun g => symm_tf (hs g), fun _ => trace_tf _, ?_⟩ g
  intro i j e
  rw [← pullT_apply, ← tf_pull (ortho_rel e), pullT_apply, ← rankTwo_apply, hu.law e]

end RotationTensor

/-! ## Reading the differential operators

The proofs use the tensoriality above to verify the conditions for
`Angular.pick_apply`. In a couple places we use that componentwise
evaluation of two-term sums agrees with summing the evaluations
definitionally.
-/

open Angular (D DD)

theorem gr_apply (u : Scalar m) (g : SO) :
    gr u g = fun i => D g i u :=
  ((RotationTensor.scalar u).first (u := u)).pick1 g

theorem dv_apply (u : Vec m) (g : SO) :
    dv u g = ∑ i, D g i u i := by
  simp only [dv, project_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  exact ((RotationTensor.vec u).first (u := u)).contract.pick0 g

theorem lap_apply (u : Scalar m) (g : SO) :
    lap u g = ∑ i, DD g i i u := by
  simp only [lap, project_apply, _root_.sum_apply]
  exact ((RotationTensor.scalar u).second (u := u)).contract.pick0 g

theorem dvt_apply (u : TF m) (g : SO) :
    dvt u g = fun i => ∑ j, D g j u j i := by
  have h := ((RotationTensor.tensor u).first (u := u)).contract
  have h' : RotationTensor.Good m RotationTensor.oneForm (fun g i => ∑ j, D g j u j i) := by
    convert h using 1
    funext g i
    rw [Finset.sum_apply]
  simp only [dvt, project_apply]
  exact h'.pick1 g

theorem dvdv_apply (u : TF m) (g : SO) :
    dvdv u g = ∑ i, ∑ j, DD g i j u i j := by
  have h := ((RotationTensor.tensor u).second (u := u)).flip23.contract.contract
  have h' : RotationTensor.Good m RotationTensor.base (fun g => ∑ i, ∑ j, DD g i j u i j) := by
    convert h using 1
    funext g
    rw [Finset.sum_comm]
    simp only [Finset.sum_apply]
  simp only [dvdv, project_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  exact h'.pick0 g

theorem symGr_apply (u : Vec m) (g : SO) :
    symGr u g = tf (of fun i j => (2⁻¹:ℂ) * (D g i u j + D g j u i)) := by
  have h := (RotationTensor.vec u).first (u := u)
  have h' : RotationTensor.Good m RotationTensor.rankTwo (fun g i j => (2⁻¹:ℂ) * (D g i u j + D g j u i)) :=
    (h.add h.flip).smul _
  refine h'.pick2 ?_ g
  intro g
  refine Matrix.ext fun i j => ?_
  exact congrArg ((2⁻¹:ℂ) * ·) (add_comm ..)

theorem Angular.DD_comm {b : Fiber} (u : Angular b m) (g : SO) (i j : Fin 2) :
    DD g i j u = DD g j i u :=
  pd_comm (u.contDiff_read g).contDiffAt i j

theorem hes_apply (u : Scalar m) (g : SO) :
    hes u g = tf (of fun i j => DD g i j u) := by
  have h := (RotationTensor.scalar u).second (u := u)
  exact h.pick2 (fun g => Matrix.ext fun _ _ => u.DD_comm g _ _) g

theorem rotrot_apply (u : Vec m) (g : SO) :
    rotrot u g = fun i => (∑ j, (DD g j i u j - DD g j j u i)) + 2⁻¹ * u g i := by
  have h := (RotationTensor.vec u).second (u := u)
  have h' : RotationTensor.Good m RotationTensor.oneForm (fun g i => ∑ j, (DD g j i u j - DD g j j u i)) := by
    convert h.flip23.contract.sub h.contract using 1
    funext g i
    simp only [Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply]
  exact (h'.add ((RotationTensor.vec u).smul 2⁻¹)).pick1 g

/-! ## TF identities for jets -/

namespace Angular

private theorem pd_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) {f : V 2 → E} (df : Differentiable ℝ f)
    (h : ∀ x, L (f x) = f x) (i : Fin 2) (x) :
    L (pd i f x) = pd i f x :=
  calc
    _ = pd i (fun x => L (f x)) x :=
      (pd_clm_comp (L.restrictScalars ℝ) (df x)).symm
    _ = _ := by rw [funext h]

section
variable {b : Fiber} (u : Angular b m) (L : b.E →L[ℂ] b.E) (h : ∀ g, L (u g) = u g)
include h

theorem D_fixed (g : SO) (i : Fin 2) : L (D g i u) = D g i u :=
  pd_fixed L (u.d_read g) (fun _ => h _) i 0

theorem DD_fixed (g : SO) (i j : Fin 2) : L (DD g i j u) = DD g i j u :=
  pd_fixed L (u.d_pd g j) (pd_fixed L (u.d_read g) (fun _ => h _) j) i 0

end

end Angular

namespace TF

variable (u : TF m) (g : SO) (i j : Fin 2)

theorem tf_self : tf (u g) = u g := by
  rw [tf_apply, u.trace, zero_div, zero_smul, sub_zero]

theorem D_symm : (D g i u).IsSymm :=
  u.D_fixed trn u.symm g i

theorem DD_symm : (DD g i j u).IsSymm :=
  u.DD_fixed trn u.symm g i j

theorem D_trace : (D g i u).trace = 0 := by
  rw [← u.D_fixed tf u.tf_self, trace_tf]

theorem DD_trace : (DD g i j u).trace = 0 := by
  rw [← u.DD_fixed tf u.tf_self, trace_tf]

end TF

/-! ## Monopole -/

namespace Angular

variable {b : Fiber} (u : Angular b 0) (g : SO)

theorem read_low : read u g = fun _ => u g :=
  funext fun _ => u.const_val _ _

theorem D_low (i : Fin 2) : D g i u = 0 := by
  rw [D_apply, read_low, pd_const]

theorem DD_low (i j : Fin 2) : DD g i j u = 0 := by
  rw [DD_apply, read_low, show pd j (fun _ => u g) = fun _ => 0 from
    funext fun _ => pd_const _, pd_const]

end Angular

theorem spin_low (u : Gas 0) : spin u = 0 :=
  Angular.ext _ _ (fun g => by rw [spin_apply, Angular.D_low, Angular.zero_apply])

theorem lap_low (u : Scalar 0) : lap u = 0 :=
  Angular.ext _ _ fun g => by
    rw [lap_apply, Angular.zero_apply]
    exact Finset.sum_eq_zero (fun i _ => u.DD_low g i i)

theorem moment0_low (u : Gas 0) (g : SO) :
    moment0 u g = 2 * u g := by
  rw [moment0_apply, show (fun t => u (g * SO.phase t)) = (fun _ => u g) from
    funext fun _ => u.const_val ..]
  have h : -π ≤ π := (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_const,
    Complex.real_smul, smul_eq_mul, ← mul_assoc, sub_neg_eq_add, ← two_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm 2 (π:ℂ), ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Real.pi_ne_zero), one_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
