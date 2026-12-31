module

import all OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic.Frame
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonStretch

/-!
# The quadrature for displacement, in phase variables

Use time-dependent momentum rescaling by `exp (κ * t)`, so our ray
becomes periodic (`z`). If `v` denotes a phase variation in these coordinates,
further divide the entire variation by `exp (κ / 2 * t)` for symplectic
normalization.

Variables in the periodic slow-mode frame:

* `f`, position coefficients of the (normalized) variation
* `l`, pairings with slow modes via symplectic form
* `β`, diagonal of positive rates

We derive the triangular system

  l' = β l,    G (f' + β f) = l

for the emitted beam (f = 0 initially), where G is `gram`. Thus l is
explicit, and the equation for f is the quadrature of the paper.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic

set_option autoImplicit false

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.Ray
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open StableAttractors StableAttractors.Extensions
open scoped StableAttractors.Price

variable (o : Optic)

def β (i : Fin 2) := o.κ / 2 - o.b i

def A (t : ℝ) : Phase 3 →L[ℝ] Phase 3 :=
  fderiv ℝ (drive o.g o.κ t) (o.z t) -
    (o.κ / 2) • ContinuousLinearMap.id ℝ (Phase 3)

variable (a : ℝ) (p : X 3)

def v (t : ℝ) :=
  exp (-(o.κ / 2) * t) • jump o.g o.κ o.z a t (0, exp (o.κ * a) • p)

def f (t : ℝ) := o.coords t (o.v a p t).1
def l (t : ℝ) : X 2 := fun i => exp (o.β i * t) * o.R a p i

theorem β_pos (i : Fin 2) : 0 < o.β i :=
  sub_pos.mpr (o.mark.ordered.range i).2

theorem scaled : Scaled o.g o.L o.κ o.z :=
  o.mark.scaled o.dom

theorem mix_f (t : ℝ) : o.mix t (o.f a p t) = (o.v a p t).1 := by
  apply o.mix_coords
  rw [← omega_vertical, ← radialMap_eq, ← o.scaled.jump_radial a, v,
    omega_smul_R, o.scaled.jump_omega, radialMap_eq, omega_vertical]
  simp

theorem init : o.f a p a = 0 := by
  rw [← o.mix_zero a, o.mix_f, v, jump_self, Prod.smul_fst]
  exact smul_zero _

theorem omega_v (t : ℝ) (i : Fin 2) :
    omega (o.v a p t) (o.m.slow i t) = o.l a p t i := by
  apply mul_left_cancel₀ (exp_ne_zero (o.b i * (t-a)))
  rw [← omega_smul_R, ← o.mark.move_slow o.dom, v, omega_smul_L,
    o.scaled.jump_omega, omega_vertical, smul_dotProduct, smul_eq_mul]
  change _ = _ * (exp (o.β i * t) * (exp (o.b i * a) * (p ⬝ᵥ (o.m.slow i a).1)))
  unfold β
  price +logs

theorem displacement_eq (t : ℝ) :
    displacement o.P o.ray a t p =
      X.cons 0 (exp (o.κ / 2 * t) • o.mix t (o.f a p t)) := by
  have he : dil (exp (-o.κ * a)) (0, exp (o.κ * a) • p) = (0, p) := by
    simp [dil, smul_smul, ← exp_add, neg_mul]
  rw [o.mix_f, v, Prod.smul_fst, smul_smul, ← exp_add, neg_mul, add_neg_cancel, exp_zero,
    one_smul, displacement, o.flow_P, ← he, ray, Mark.ray,
    (o.scaled.flows a t).diff_dil (exp_pos _)]
  rfl

theorem A_apply (t : ℝ) (w : Phase 3) :
    o.A t w = fderiv ℝ (drive o.g o.κ t) (o.z t) w - (o.κ / 2) • w :=
  rfl

theorem exp_hasDeriv (k t : ℝ) : HasDerivAt (fun s => exp (k * s)) (k * exp (k * t)) t := by
  simpa only [sub_zero] using exponent_der k 0 t

theorem deriv_v (t : ℝ) :
    HasDerivAt (o.v a p) (o.A t (o.v a p t)) t := by
  rw [A_apply, v, map_smul, sub_eq_add_neg, ← neg_smul, smul_smul]
  exact (exp_hasDeriv _ _).smul (o.scaled.jump_deriv a t _)

theorem diff_f (t : ℝ) : DifferentiableAt ℝ (o.f a p) t :=
  o.diff_coords (o.deriv_v a p t).fst_val.differentiableAt

theorem deriv_l (t : ℝ) : HasDerivAt (o.l a p) (o.β * o.l a p t) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [Pi.mul_apply, l]
  rw [← mul_assoc]
  exact (exp_hasDeriv _ _).mul_const _

theorem deriv_slow (i : Fin 2) (t : ℝ) :
    HasDerivAt (o.m.slow i) (o.A t (o.m.slow i t) + o.β i • o.m.slow i t) t := by
  rw [A_apply, β, sub_smul, ← add_sub_assoc, sub_add_cancel]
  exact o.mark.deriv_slow i t

/-- After subtracting the slow lift of the position variation, the residual
variation is vertical, with momentum against the basis given by l. -/
def w (t : ℝ) := o.v a p t - ∑ i, o.f a p t i • o.m.slow i t

theorem vertical (t : ℝ) : (o.w a p t).1 = 0 := by
  rw [w, Prod.fst_sub, Prod.fst_sum, sub_eq_zero]
  exact (o.mix_f a p t).symm

theorem omega_w (t : ℝ) (i : Fin 2) :
    omega (o.w a p t) (o.m.slow i t) = o.l a p t i := by
  simp [w, Fin.sum_univ_two, omega_sub_L, omega_add_L, omega_smul_L,
    o.mark.omega_slow o.dom, omega_v]

theorem vertical_deriv (t : ℝ) :
    (o.A t (o.w a p t)).1 = o.mix t (deriv (o.f a p) t + o.β * o.f a p t) := by
  have h : HasDerivAt (o.w a p) (o.A t (o.w a p t) -
      ∑ i, (deriv (o.f a p) t + o.β * o.f a p t) i • o.m.slow i t) t := by
    rw [w, map_sub, map_sum, sub_sub, ← Finset.sum_add_distrib]
    unfold w
    refine (o.deriv_v a p t).sub (HasDerivAt.fun_sum (fun i _ => ?_))
    rw [map_smul, Pi.add_apply, Pi.mul_apply, add_comm _ (o.β i * _), add_smul,
      ← add_assoc, mul_comm, ← smul_smul, ← smul_add]
    exact (hasDerivAt_pi.mp (o.diff_f a p t).hasDerivAt i).smul (o.deriv_slow i t)
  have d := h.fst_val
  simp only [vertical, Prod.fst_sub, Prod.fst_sum] at d
  exact sub_eq_zero.mp (d.unique (hasDerivAt_const _ _))

theorem vertical_speed (t : ℝ) (r : X 3) :
    (o.A t (0, r)).1 = fderiv ℝ (speed (o.g (o.x t)) 0) (o.z t).2 r := by
  have h := o.good_z t
  have hm : ContinuousAt (fun p => (t, ((o.z t).1, p))) (o.z t).2 := by fun_prop
  have he : (fun p => (rhs o.g 0 t ((o.z t).1, p)).1) =ᶠ[𝓝 (o.z t).2]
      speed (o.g (o.x t)) 0 := by
    filter_upwards [hm.eventually h.eventually] with p hp
    exact hp.rhs_fst
  have d : DifferentiableAt ℝ (rhs o.g 0 t) ((o.z t).1, (o.z t).2) := h.reg_rhs.right.diff1
  rw [← he.fderiv_eq, fderiv_right d.fst, d.hasFDerivAt.fst.fderiv, A_apply, drive_diff_eq _ h]
  simp [radialMap_eq]

/-- Pair vertical derivative with the basis. -/
theorem quadrature (t : ℝ) :
    o.gram t (deriv (o.f a p) t + o.β * o.f a p t) = o.l a p t := by
  have ht := (o.good t).temporal
  have hs := ht.slice_posDef.isMetric
  have hr : 0 < radicand (o.g (o.x t)) 0 (o.z t).2 := (o.good_z t).rad
  obtain ⟨r, hv⟩ : ∃ r, o.w a p t = (0, r) := ⟨_, Prod.ext (o.vertical a p t) rfl⟩
  funext i
  rw [gram, ← o.vertical_deriv, ← o.omega_w, hv, o.vertical_speed, fderiv_speed ht hr,
    omega_vertical, Mat.bil_smul_right, Mat.bil_sub_right, Mat.bil_smul_right,
    hs.bil_inv_mv_right, hs.bil_inv_mv_right, dotProduct_comm _ (o.z t).2, o.B_transverse,
    smul_zero, sub_zero]
  change _ * (o.pulse t * _) = _
  rw [inv_mul_cancel_left₀ (o.pulse_pos t).ne', dotProduct_comm]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic
