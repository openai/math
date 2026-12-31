module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLensScales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereAngular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Rotating the exactly optical wave operator

Basic rotation calculus, commutators, polar optical geometry and symbol
estimates. This file supports all three branches of the focus proof
(`Solve`, matched profiles, and construction of the table).

For `Solve` in particular: the perturbation of the flat principal
operator only costs one derivative and one rotation (see `touch`).
This persists in the rotation commutator thanks to the Lie algebra
of rotations. Similarly with time translation instead of rotation
(with corresponding coefficient gain). See `PlateOK.principal_turn`,
`Table.principal_turn_bound` and `PlateOK.gap_comm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ER.Tensor Est PD Price

open ER
open scoped Accelerate FastAdditive Fly
set_option synthInstance.maxSize 512
open Corner (rad dir)
open Robust (Princip principal flat)
open MeasureTheory Topology
open Filter hiding principal
open scoped ContDiff Real

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Vector fields -/

/-- Kronecker symbol for indices. -/
def spike {I : Type} [DecidableEq I] (i j : I) : ℝ := if i = j then 1 else 0

/-- Skew matrices (Jacobians of the rotation vector fields). -/
def spin (m : Rot) (i j : Fin 4) : ℝ :=
  spike i m.2.succ * spike j m.1.succ - spike i m.1.succ * spike j m.2.succ

section
variable (m : Rot)

lemma spin_skew (i j : Fin 4) : spin m i j = -spin m j i := by
  unfold spin; ring

lemma spin_zero (i : Fin 4) : spin m i 0 = 0 := by
  simp [spin, spike, Ne.symm (Fin.succ_ne_zero _)]

lemma spin_axis (i : Fin 4) : ∑ j, spin m i j * e₀ j = 0 := by simp [e₀, spin_zero]

lemma omega_spin (x : Pt) (i) : omega m x i = ∑ j, spin m i j * x j := by
  simp [spin, spike, omega, rotVec, sub_mul, Finset.sum_sub_distrib]

lemma omega_zero (x : Pt) : omega m x 0 = 0 := by
  simp [omega, rotVec, Ne.symm (Fin.succ_ne_zero _)]

lemma omega_back (k : ℝ) (x : Pt) : omega m (back k x) = omega m x := by
  simp [omega, rotVec, back]

lemma pd_omega (x : Pt) (j i) : pd j (omega m) x i = spin m i j := by
  unfold omega rotVec
  pdiff
  ein_tensor [spin, spike, axis_apply]

end

/-! ## Rotation calculus -/

section
variable (m : Rot) {u v : Pt → E} {x : Pt}

lemma turn_sum_pd (u : Pt → E) (x : Pt) :
    turn m u x = ∑ i, omega m x i • pd i u x := by
  simp [turn, rotT, rot, omega, rotVec, sub_smul, Finset.sum_sub_distrib]

lemma turn_fderiv (u : Pt → E) (x : Pt) :
    turn m u x = fderiv ℝ u x (omega m x) := by
  rw [turn_sum_pd, fderiv_eq_sum]; rfl

@[est] lemma cAt_turn {k} (hu : CAt (k+1) u x) : CAt k (turn m u) x :=
  hu.rotT _ _ le_rfl

lemma turn_clm (A : E →L[ℝ] F) (hu : CAt 1 u x) :
    turn m (fun y => A (u y)) x = A (turn m u x) :=
  rot_clm _ _ _ hu.diff1

lemma turn_app {I : Type} [Fintype I] {f : Pt → I → E}
    (hf : CAt 1 f x) (i : I) :
    turn m (fun y => f y i) x = turn m f x i :=
  turn_clm m (u := f) (ContinuousLinearMap.proj i) hf

lemma turn_pi {I : Type} [Fintype I] {f : I → Pt → E}
    (hf : ∀ i, CAt 1 (f i) x) :
    turn m (fun y i => f i y) x = fun i => turn m (f i) x := by
  funext i
  exact (turn_app m (f := fun y i => f i y) (CAt.pi_iff.mpr hf) i).symm

lemma turn_prod {f : Pt → E} {g : Pt → F} (hf : CAt 1 f x) (hg : CAt 1 g x) :
    turn m (fun y => (f y, g y)) x = (turn m f x, turn m g x) := by
  have hu : CAt 1 (fun y => (f y, g y)) x := by est
  exact Prod.ext (turn_clm m (.fst ..) hu).symm (turn_clm m (.snd ..) hu).symm

lemma turn_sum {I : Type} [Fintype I] {f : I → Pt → E}
    (hf : ∀ i, CAt 1 (f i) x) :
    turn m (fun y => ∑ i, f i y) x = ∑ i, turn m (f i) x :=
  rot_sum _ _ (fun i _ => (hf i).diff1)

lemma turn_const (a : E) (x : Pt) :
    turn m (fun _ => a) x = 0 := rot_const _ _ _ _

lemma turn_add (hu : CAt 1 u x) (hv : CAt 1 v x) :
    turn m (fun y => u y + v y) x = turn m u x + turn m v x :=
  rot_add _ _ hu.diff1 hv.diff1

lemma turn_sub (hu : CAt 1 u x) (hv : CAt 1 v x) :
    turn m (fun y => u y - v y) x = turn m u x - turn m v x :=
  rot_sub _ _ hu.diff1 hv.diff1

lemma turn_smul {f : ScalF} (hf : CAt 1 f x) (hu : CAt 1 u x) :
    turn m (fun y => f y • u y) x =
      turn m f x • u x + f x • turn m u x :=
  rot_smul _ _ hf.diff1 hu.diff1

lemma turn_mul {f g : ScalF} (hf : CAt 1 f x) (hg : CAt 1 g x) :
    turn m (fun y => f y * g y) x =
      turn m f x * g x + f x * turn m g x :=
  turn_smul m hf hg

lemma turn_congr (h : u =ᶠ[𝓝 x] v) : turn m u x = turn m v x :=
  rot_local _ _ h

lemma turn_grad (hu : CAt 2 u x) (i) :
    turn m (grad4 u) x i = turn m (pd i u) x := by
  simpa only [grad4] using
    (turn_app m (f := grad4 u) (by unfold grad4; est) i).symm

lemma turn_pd (hu : CAt 2 u x) (i) :
    turn m (pd i u) x =
      pd i (turn m u) x - ∑ j, spin m j i • pd j u x := by
  unfold turn rotT
  rw [pd_rot _ _ hu, add_sub_assoc]
  simp [spin, spike, sub_smul, Finset.sum_sub_distrib, eq_comm]

lemma turn_hessian (hu : CAt 3 u x) (i j) :
    turn m (pds [i, j] u) x =
      pds [i, j] (turn m u) x -
        (∑ k, spin m k j • pds [i, k] u x) -
        (∑ k, spin m k i • pds [k, j] u x) := by
  have h : turn m (pd j u) =ᶠ[𝓝 x]
      fun y => pd j (turn m u) y - ∑ k, spin m k j • pd k u y := by
    filter_upwards [hu.ev (by decide)] with y hy
    exact turn_pd m (hy.lower (by decide)) j
  simp only [pds_cons, pds_nil]
  rw [turn_pd m (by est), pd_congr _ h]
  pdiff
  rfl

lemma turn_bilin {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G)
    {f : Pt → E} {g : Pt → F} (hf : CAt 1 f x) (hg : CAt 1 g x) :
    turn m (fun y => L (f y) (g y)) x =
      L (turn m f x) (g x) + L (f x) (turn m g x) := by
  rw [turn_fderiv, turn_fderiv, turn_fderiv, add_comm]
  rw [(L.hasFDerivAt_of_bilinear hf.diff1.hasFDerivAt hg.diff1.hasFDerivAt).fderiv]
  rfl

end

lemma turn_time_only {φ : ℝ → E} {x : Pt} (h : DifferentiableAt ℝ φ (x 0)) (m) :
    turn m (fun y : Pt => φ (y 0)) x = 0 := by
  let L : Pt →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  rw [turn_fderiv]
  change fderiv ℝ (fun y => φ (L y)) x (omega m x) = 0
  have hL : L (omega m x) = 0 := omega_zero ..
  rw [fderiv_comp_clm L (by exact h), hL, map_zero]

/-! ## Rotation bracket -/

/-- Structure constants for the redundant set of rotations. -/
def thread (m n r : Rot) : ℝ :=
  spike r (m.1, n.2) * spike m.2.succ n.1.succ -
  spike r (m.2, n.2) * spike m.1.succ n.1.succ -
  spike r (m.1, n.1) * spike m.2.succ n.2.succ +
  spike r (m.2, n.1) * spike m.1.succ n.2.succ

private lemma route {I : Type} [Fintype I] [DecidableEq I] (j : I) (f : I → ℝ) :
    ∑ i, spike i j * f i = f j := by simp [spike]

/-- Rotation Lie bracket. -/
lemma weave (m n : Rot) (x) (i) :
    turn m (omega n) x i =
      (∑ j, spin m i j * omega n x j) + ∑ r, thread m n r * omega r x i := by
  simp only [thread, sub_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, route, turn_sum_pd, Finset.sum_apply, Pi.smul_apply, pd_omega]
  ein_tensor [spike, omega, rotVec, axis_apply, spin]

/-! ## Commutator with principal coefficient -/

/-- Coefficient of perturbation in rotation commutator. -/
def torque (m : Rot) (W : Twist) (x : Pt) (r : Rot) (i) :=
  turn m W x r i - (∑ j, spin m i j * W x r j) +
    ∑ n, thread m n r * W x n i

lemma flat_formula (i j) :
    flat i j = 2 * e₀ i * e₀ j - (if i = j then 1 else 0) := by
  simp only [flat, e₀, axis_apply]
  by_cases h : i = j
  · subst j; by_cases g : i = 0 <;> norm_num [g]
  · by_cases hi : i = 0
    · subst i; simp [h, Ne.symm h]
    · simp [h, hi]

lemma flat_spin (m : Rot) (i j) :
    (∑ k, spin m i k * flat k j) + (∑ k, spin m j k * flat i k) = 0 := by
  ein_tensor [flat_formula] with [spin_skew m, spin_axis m]

/-- Lie derivative of the principal matrix along a rotation. It still
has a tangential index, because rotations close under bracket.
The flat term drops out. -/
lemma turn_G (m : Rot) {W : Twist} {x : Pt} (hw : CAt 1 W x) (i j) :
    turn m W.G x i j =
      outrigger (torque m W x) x i j +
      (∑ k, spin m i k * W.G x k j) + (∑ k, spin m j k * W.G x i k) := by
  unfold Twist.G outrigger torque
  rw [turn_sum_pd]
  pdiff
  ein_tensor [turn_sum_pd] with [flat_spin m i j, fun n => weave m n x]

lemma G_symm (W : Twist) (x : Pt) (i j) : W.G x i j = W.G x j i := by
  ein_tensor [Twist.G, flat_formula, outrigger]

/-! ## Perturbation and commutators -/

section
variable {x : Pt} {W : Twist} {u : TenF}

/-- Only costs one derivative and one rotation. -/
def touch (w : Rot → Pt) (u : TenF) (x : Pt) :=
  ∑ m, ∑ i, (2 * w m i) • turn m (grad4 u) x i

lemma touch_eq (hu : CAt 2 u x) (w : Rot → Pt) :
    touch w u x = ∑ i, ∑ j, outrigger w x i j • pds [i, j] u x := by
  ein_tensor [touch, outrigger, turn_grad _ hu, turn_sum_pd, pds_cons, pds_nil] with
    [fun i j => pd_comm i j hu]

lemma principal_eq (hu : CAt 2 u x) :
    principal W.G u x = principal (fun _ => flat) u x + touch (W x) u x := by
  rw [touch_eq hu]
  simp only [principal, Twist.G, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The principal commutator inherits a tangential index (from `turn_G`). -/
lemma turn_principal (m : Rot) (hw : CAt 1 W x) (hu : CAt 3 u x) :
    turn m (principal W.G u) x =
      principal W.G (turn m u) x + touch (torque m W x) u x := by
  rw [touch_eq (hu.lower (by decide))]
  unfold principal
  have hh (i j) : CAt 1 (pds [i, j] u) x := by simp only [pds_cons, pds_nil]; est
  simp (disch := est) only [turn_sum, turn_smul, turn_app,
    turn_hessian _ hu, turn_G _ hw]
  ein_tensor

lemma turn_mulV (m : Rot) {b : Pt → EndMat} (hb : CAt 1 b x) (hu : CAt 1 u x) :
    turn m (fun y => mulV (b y) (u y)) x =
      mulV (turn m b x) (u x) + mulV (b x) (turn m u x) :=
  turn_bilin m mulVCLM hb hu

lemma slide_principal (k : ℝ) (hu : CAt 2 u (back k x)) :
    principal W.G (slide k u) x - principal W.G u (back k x) =
      touch (gap k W x) u (back k x) := by
  rw [touch_eq hu]
  simp only [principal, pds_cons, pds_nil, pd_slide]
  ein_tensor [Twist.G, outrigger, gap, slide, Function.comp_apply, omega_back]

end

namespace PlateOK
variable {M : ℝ} {B : Plate} (h : PlateOK M B) {u : TenF}
include h

lemma smooth_low : Smooth (low B.W.G B.c) :=
  Radar.smooth_low h.smooth_G h.smooth_c

/-- How to bound a rotation of a solution by energy estimates (with a
first-order feedback term). -/
lemma principal_turn (m) (hu : Smooth u) (x) :
    principal B.W.G (turn m u) x =
      turn m (B.Q₀ u) x - (touch (torque m B.W x) u x + ∑ i,
        (mulV (turn m (low B.W.G B.c) x i) (pd i u x) +
         mulV (low B.W.G B.c x i) (turn m (grad4 u) x i))) := by
  have hp : CAt 1 (principal B.W.G u) x := by
    unfold principal
    simp only [pds_cons, pds_nil]
    est [h.smooth_G]
  rw [h.Q₀_eq hu]
  unfold wave
  rw [turn_add m hp (by est [h.smooth_low]),
    turn_principal _ (by est [h.smooth_W]) (by est), add_assoc]
  have hb := h.smooth_low x
  have hu' : CAt 2 u x := by est
  simp (disch := est) only [turn_sum, turn_mulV, turn_app, turn_grad _ hu', add_sub_cancel_right]

/-- `gap` is identity minus translation backwards. -/
lemma gap_comm (l : ℝ) (hu : Smooth u) (x) :
    gap l (B.Q₀ u) x - B.Q₀ (gap l u) x =
      touch (gap l B.W x) u (back l x) +
        ∑ i, mulV (gap l (low B.W.G B.c) x i) (pd i u (back l x)) := by
  have he : wave B.W.G (low B.W.G B.c) (gap l u) x =
      wave B.W.G (low B.W.G B.c) u x - wave B.W.G (low B.W.G B.c) (slide l u) x :=
    wave_sub _ _ (by est) (by est [slide_smooth l hu])
  rw [h.Q₀_eq hu, h.Q₀_eq (smooth_gap l hu), he, gap, Pi.sub_apply,
    sub_sub_sub_cancel_left]
  change _ - wave _ _ u (back l x) = _
  unfold wave
  rw [add_sub_add_comm, slide_principal _ (by est), ← Finset.sum_sub_distrib]
  simp only [pd_slide]
  simp only [gap, Pi.sub_apply, slide, Function.comp_apply, sub_mulV]

end PlateOK

/-! ## The radial frame -/

/-- Projection onto the time-radius block. -/
def center (x : Pt) (i j) := e₀ i * e₀ j + normal x i * normal x j

section
variable {x : Pt} {k : ℕ∞}

lemma tail_ne (hx : 0 < rad x) : X.tail x ≠ 0 := len_pos.mp hx

lemma dir_shell (hx : 0 < rad x) : dir x ∈ shell 3 := ang_mem (tail_ne hx)

lemma rad_dir (x : Pt) : rad x • dir x = X.tail x := len_smul_ang _

lemma normal_zero (x : Pt) : normal x 0 = 0 := rfl

lemma normal_dot (hx : 0 < rad x) : normal x ⬝ᵥ normal x = 1 := by
  rw [normal, X.dot_cons, ← len_sq_dot, len_of_mem_shell (dir_shell hx)]
  norm_num

lemma resolve (x : Pt) (i) : rad x * normal x i = x i - x 0 * e₀ i := by
  cases i using Fin.cases with
  | zero => simp [normal_zero, e₀]
  | succ i =>
    simpa [e₀, normal, X.tail] using congrFun (rad_dir x) i

lemma omega_normal (x : Pt) (m) :
    rad x • omega m (normal x) = omega m x := by
  simp [omega, rotVec, smul_sub, smul_smul, resolve, e₀]

lemma omega_dot (x : Pt) (m) : omega m x ⬝ᵥ normal x = 0 := by
  rw [← omega_normal, smul_dotProduct]
  have (v : Pt) : omega m v ⬝ᵥ v = 0 := by
    simp [omega, rotVec, sub_dotProduct, smul_dotProduct, axis_pi]
    ring
  rw [this, smul_zero]

lemma ray_zero (s) (x : Pt) : ray s x 0 = 1 := by simp [ray, e₀, normal_zero]

lemma omega_ray (s) (x : Pt) (m) : omega m x ⬝ᵥ ray s x = 0 := by
  simp [ray, e₀, dotProduct_add, dotProduct_smul, omega_dot, axis_pi, omega_zero]

lemma omega_frame (x : Pt) (i j) :
    ∑ m, omega m x i * omega m x j =
      2 * rad x ^ 2 * ((if i = j then 1 else 0) - center x i j) := by
  cases i using Fin.cases with
  | zero => simp [omega_zero, center, e₀, normal_zero, eq_comm]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [omega_zero, center, e₀, normal_zero]
    | succ j =>
      rw [Fintype.sum_prod_type]
      simp only [omega, rotVec_succ, X.cons_succ]
      rw [spatial, show len (X.tail x) = rad x from rfl]
      ein_tensor [center, e₀, axis_apply, Fin.succ_ne_zero, ite_false,
        normal, X.cons_succ, Fin.succ_inj, ← rad_dir x]
where
  spatial (y : X 3) (i j) :
      ∑ a, ∑ b, rotVec a b y i * rotVec a b y j =
        2 * len y ^ 2 * (if i = j then 1 else 0) - 2 * y i * y j := by
    ein_tensor [len_sq, rotVec, axis_apply]

@[scoped est] lemma cAt_rad (hx : 0 < rad x) : CAt k rad x := by
  unfold rad; est; exact tail_ne hx

@[scoped est] lemma cAt_dir (hx : 0 < rad x) : CAt k dir x :=
  (contDiffAt_ang (tail_ne hx)).comp _ X.contDiff_tail.contDiffAt

@[scoped est] lemma cAt_normal (hx : 0 < rad x) : CAt k normal x := by
  unfold normal; est

@[scoped est] lemma cAt_ray (s) (hx : 0 < rad x) : CAt k (ray s) x := by
  unfold ray; est

@[scoped est] lemma cAt_signed (s) (hx : 0 < rad x) : CAt k (signedTime s) x := by
  unfold signedTime; est

lemma fderiv_rad (hx : 0 < rad x) (v : Pt) :
    fderiv ℝ rad x v = normal x ⬝ᵥ v := by
  change fderiv ℝ (fun y => len (X.tailL 3 y)) x v = _
  rw [fderiv_comp_clm (X.tailL 3) (f := len) (x := x) (differentiableAt_len (tail_ne hx)),
    X.tailL_apply, fderiv_len_ang (tail_ne hx), X.dot_tail (normal x)]
  simp [normal, dir]

lemma pd_rad (hx : 0 < rad x) (i) : pd i rad x = normal x i := by
  simp [pd, fderiv_rad hx, axis_pi]

lemma pd_signed (s) (hx : 0 < rad x) (i) :
    pd i (signedTime s) x = ray s x i := by
  unfold signedTime
  pdiff
  simp [ray, e₀, pd_rad hx, eq_comm]

lemma grad_signed (s) (hx : 0 < rad x) :
    grad4 (signedTime s) x = ray s x :=
  funext (pd_signed s hx)

lemma turn_signed (s) (hx : 0 < rad x) (m) :
    turn m (signedTime s) x = 0 := by
  rw [turn_sum_pd]
  simp only [pd_signed _ hx]
  exact omega_ray ..

lemma pd_normal (hx : 0 < rad x) (j i) :
    rad x * pd j normal x i = (if i = j then 1 else 0) - center x i j := by
  have h := congrArg (fun f => pd j f x)
    (show (fun y => rad y * normal y i) = _ from funext (fun y => resolve y i))
  pdiff at h
  ein_tensor [pd_rad hx, center, e₀, axis_apply] with [h]

lemma pd_time_normal (hx : 0 < rad x) : pd 0 normal x = 0 := by
  funext i
  apply mul_left_cancel₀ hx.ne'
  simp [pd_normal hx, center, e₀, normal_zero]

lemma turn_normal (hx : 0 < rad x) (m) :
    turn m normal x = omega m (normal x) := by
  rw [turn_sum_pd]
  funext i
  apply mul_left_cancel₀ hx.ne'
  rw [show rad x * omega m (normal x) i = omega m x i
    from congrFun (omega_normal x m) i]
  have h : omega m x ⬝ᵥ e₀ = 0 := by simp [e₀, axis_pi, omega_zero]
  ein_tensor [center, dotProduct] with [pd_normal hx, omega_dot x m, h]

end

/-! ## The optical pair -/

namespace Twist
open scoped TensRing

section
variable (W : Twist) (s : Bool)

lemma zero_coord (x : Pt) : W.dirV s x 0 = -poleSign s := by
  simp [dirV, normal_zero, e₀, Finset.sum_apply, omega_zero]

lemma dir_dot {x : Pt} (hx : 0 < rad x) :
    W.dirV s x ⬝ᵥ normal x = 1 := by
  simp [dirV, add_dotProduct, sub_dotProduct, sum_dotProduct, smul_dotProduct,
    normal_dot hx, e₀, axis_pi, normal_zero, omega_dot]

lemma dir_ray {x : Pt} (hx : 0 < rad x) :
    W.dirV s x ⬝ᵥ ray s x = 0 := by
  simp [ray, dotProduct_add, dotProduct_smul, dir_dot _ _ hx,
    e₀, axis_pi, zero_coord]

lemma G_ray (x : Pt) (j) :
    ∑ i, W.G x i j * ray s x i = -poleSign s * W.dirV s x j := by
  have q : ray s x j = e₀ j + poleSign s * normal x j := rfl
  have h : e₀ ⬝ᵥ ray s x = 1 := by simp [e₀, axis_pi, ray_zero]
  ein_tensor [G, outrigger, dirV, v, flat_formula, dotProduct] with
    [omega_ray s x, h, q, sq_poleSign s]

/-- Exact eikonal equation for both signs. -/
lemma optical {x : Pt} (hx : 0 < rad x) :
    nullity (W.G x) (grad4 (signedTime s) x) = 0 := by
  rw [grad_signed _ hx]
  ein_tensor [nullity, dotProduct] with [W.G_ray s x, W.dir_ray s hx]

lemma gen_front {x : Pt} (hx : 0 < rad x) (f : ScalF) :
    (∑ j, (∑ i, W.G x i j * pd i (signedTime s) x) * pd j f x) =
      -poleSign s * W.gen s f x := by
  simp only [pd_signed _ hx, G_ray, mul_assoc, ← Finset.mul_sum]
  rfl

lemma gen_rad {x : Pt} (hx : 0 < rad x) :
    W.gen s rad x = 1 := by
  unfold gen
  simp only [pd_rad hx]
  exact W.dir_dot s hx

lemma gen_fderiv (f : Pt → E) (x) :
    W.gen s f x = fderiv ℝ f x (W.dirV s x) := by
  rw [fderiv_eq_sum]
  rfl

lemma gen_eq (f : Pt → E) (x) :
    W.gen s f x =
      fderiv ℝ f x (normal x) - poleSign s • pd 0 f x +
        ∑ m, W.v s x m • turn m f x := by
  simp only [gen_fderiv, dirV, map_add, map_sub, map_smul, map_sum, turn_fderiv]
  rfl

lemma grad_split (f : ScalF) (x) (i) :
    rad x ^ 2 * pd i f x =
      rad x ^ 2 * (e₀ i * pd 0 f x + normal x i * fderiv ℝ f x (normal x)) +
      (1 / 2 : ℝ) * ∑ m, omega m x i * turn m f x := by
  have ht : ∑ j, e₀ j * pd j f x = pd 0 f x := by simp [e₀]
  ein_tensor [fderiv_eq_sum, Axes.coord_pi, turn_sum_pd, center] with [omega_frame x, ht]

end

/-! ## Projection to exact optical form -/

/-- Twist representation after dropping radial block of a symmetric
perturbation. -/
def lift (x : Pt) (H : Four (Four ℝ)) (m : Rot) (i) :=
  1 / (4 * rad x ^ 2) *
    ∑ j, (H i j + ∑ k, center x i k * H k j) * omega m x j

lemma outrigger_lift {x : Pt} (hx : 0 < rad x) {H : Four (Four ℝ)}
    (symm : ∀ i j, H i j = H j i) (i j) :
    outrigger (lift x H) x i j =
      H i j - ∑ k, ∑ l, center x i k * H k l * center x j l := by
  have hc (i j) : center x i j = center x j i := by unfold center; ring
  have hi : (4 * rad x ^ 2)⁻¹ * (4 * rad x ^ 2) = 1 :=
    inv_mul_cancel₀ (by positivity)
  unfold outrigger lift
  tens_ring [omega_frame x, symm, hc, hi]

/-- Eikonal error. -/
def miss (x : Pt) (H : Four (Four ℝ)) (s : Bool) := nullity H (ray s x)

/-- Reconstructed radial-block error. -/
def defect (x : Pt) (H : Four (Four ℝ)) (i j : Fin 4) :=
  (e₀ i * normal x j + normal x i * e₀ j) / 4 *
    (miss x H true - miss x H false) +
  normal x i * normal x j / 2 * (miss x H true + miss x H false)

lemma missed_block (x : Pt) {H : Four (Four ℝ)}
    (symm : ∀ i j, H i j = H j i) (zero : H 0 0 = 0) (i j) :
    ∑ k, ∑ l, center x i k * H k l * center x j l = defect x H i j := by
  have h : ∑ k, ∑ l, H k l * e₀ k * e₀ l = 0 := by simp [e₀, zero]
  ein_tensor [defect, miss, nullity, center, ray, poleSign_true, poleSign_false] with [symm, h]

/-- Error from projecting a candidate principal matrix (normalized). -/
lemma projection {x : Pt} (hx : 0 < rad x)
    {M : Four (Four ℝ)} (symm : ∀ i j, M i j = M j i) (unit : M 0 0 = 1)
    {W : Twist} (hw : W x = lift x (M-flat)) :
    M - W.G x = defect x M := by
  have hs (i j) : (M-flat) i j = (M-flat) j i := by
    ein_tensor [flat_formula] with [symm]
  have hu : (M-flat) 0 0 = 0 := sub_eq_zero.mpr unit
  have hm (s) : miss x (M-flat) s = miss x M s := by
    have z : G 0 x = flat := by ext; simp [G, outrigger]
    have h := optical 0 s hx
    rw [grad_signed s hx, z] at h
    ein_tensor [miss, nullity] with [h]
  funext i j
  change M i j - (flat i j + outrigger (W x) x i j) = _
  rw [hw, outrigger_lift hx hs, missed_block x hs hu]
  simp only [defect, hm, Pi.sub_apply]
  abel

end Twist

open scoped Weigh

/-! ## Symbol estimates -/

variable {K : Scale}
local notation "k" => (K.val)
local notation "ε" => (a K.val)

section Polar
variable {G : Gauge} {x : ℋ Pt}

lemma sym_space (h : G.Dom (rad x) (rho k x)) (i : Fin 3) :
    G.Sym ⊤ (fun y : Pt => y i.succ) x (con k x) (rho k x) := by
  refine Gauge.Drift.sym ?_ (((dom_tail x).coord i).trans h)
  refine Gauge.Drift.of_linear (fun [Cur] => (ContinuousLinearMap.proj i.succ : Pt →L[ℝ] ℝ)) ?_
  intro j
  simp only [ContinuousLinearMap.proj_apply, axis_apply]
  by_cases hij : i.succ = j
  · subst j; simp only [con, i.succ_ne_zero, ↓reduceIte]
    weigh [radial K x]
  · simp only [hij, ↓reduceIte]
    weigh

variable (K) in
lemma sym_tail (h : Ev (rad x ≤ 2)) :
    G.Sym ⊤ X.tail x (con k x) (rho k x) :=
  .pi (sym_space (rad_over₂ K h))

variable (K) in
lemma sym_omega (h : Ev (rad x ≤ 2)) (m : Rot) :
    G.Sym ⊤ (omega m) x (con k x) (rho k x) := by
  unfold omega rotVec
  est [sym_space (rad_over₂ (G := G) K h)]
  weigh

lemma sym_rad_sq (h : G.Dom (rad x) (rho k x)) :
    G.Sym ⊤ (fun y => rad y ^ 2) x (con k x) (rho k x ^ 2) := by
  simp only [Corner.rad, len_sq]
  dsimp only [X.tail]
  est [sym_space h]

lemma sym_rad_of (hx : Ev (k⁻¹ ≤ rad x)) (h : G.Dom (rad x) (rho k x)) :
    G.Sym ⊤ rad x (con k x) (rho k x) := by
  have lo : Ev (rho k x ≤ 2 * rad x) := by
    evt [hx]; rw [two_mul]; exact add_le_add (min_le_right ..) hx
  have hs := (sym_rad_sq h).drift.sqrt (by weigh [radial K x, hx, lo]) (by weigh [hx])
  simp only [Real.sqrt_sq (rad_nn _)] at hs
  exact hs.mono h

variable (hx : Ev (K.val⁻¹ ≤ rad x ∧ rad x ≤ 2))
include hx

lemma sym_rad : G.Sym ⊤ rad x (con k x) (rho k x) :=
  sym_rad_of (Ev.and_iff.mp hx).1 (rad_over₂ K (bulk_cap hx))

lemma sym_inv_rad : G.Sym ⊤ (fun y => (rad y)⁻¹) x (con k x) (rho k x)⁻¹ :=
  (sym_rad hx).inv (by weigh [bulk hx]) (by weigh [hx])

lemma sym_dir : G.Sym ⊤ dir x (con k x) 1 :=
  ((sym_inv_rad hx).smul (sym_tail K (bulk_cap hx))).mono (by weigh)

lemma sym_normal : G.Sym ⊤ normal x (con k x) 1 := by
  unfold normal
  est [sym_dir (G := G) hx]
  weigh

lemma sym_ray (s) : G.Sym ⊤ (ray s) x (con k x) 1 := by
  unfold ray
  est [sym_normal (G := G) hx]
  weigh

lemma sym_center : G.Sym ⊤ center x (con k x) 1 := by
  unfold center
  est [sym_normal (G := G) hx]
  weigh

lemma sym_signed_grad (s) : G.Sym ⊤ (grad4 (signedTime s)) x (con k x) 1 := by
  apply (sym_ray hx s).congr
  evt [bulk_pos hx] with hr
  exact (near_lt_rad hr).mono fun _ hy => grad_signed s hy

end Polar

lemma turn_grad_eq (f : Pt → E) (m) :
    turn m f = fun x => ∑ i, omega m x i • grad4 f x i :=
  funext fun x => turn_sum_pd m f x

lemma sym_turn {G : Gauge} {x : ℋ Pt} {f : ℋ (Pt → E)} {r : ℋ ℝ}
    (h : G.Sym ⊤ f x (con k x) r) (hx : Ev (rad x ≤ 2)) (m) :
    G.Sym ⊤ (turn m f) x (con k x) r := by
  simp only [turn_grad_eq]
  est [sym_omega (G := G) K hx, h.con_grad]
  weigh

/-! ## Radial shutters -/

/-- Mask to the outside of the core. -/
def iris (h : ℝ) (x : Pt) :=
  Real.smoothTransition (100 * (rad x ^ 2 * (h ^ 2)⁻¹ - 1))

lemma iris_smooth (h : ℝ) : Smooth (iris h) :=
  smooth_of (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul
      (((contDiff_len_sq.comp X.contDiff_tail).mul contDiff_const).sub contDiff_const)))

lemma iris_nn (h : ℝ) (x : Pt) : 0 ≤ iris h x :=
  Real.smoothTransition.nonneg _

lemma iris_bound (h : ℝ) (x : Pt) : |iris h x| ≤ 1 := by
  rw [abs_of_nonneg (iris_nn ..)]
  exact Real.smoothTransition.le_one _

lemma iris_zero {h : ℝ} (hh : 0 < h) {x : Pt} (hx : rad x ≤ h) :
    iris h x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  price only [hh, hx, rad_nn x]

lemma iris_one {h : ℝ} (hh : 0 < h) {x : Pt} (hx : 101/100 * h ≤ rad x) :
    iris h x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [← div_le_iff₀' (by norm_num), le_sub_iff_add_le, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  price only [pow_le_pow_left₀ (by positivity) hx 2]

lemma iris_shut {h : ℝ} (hh : 0 < h) {x : Pt} (hx : rad x < h) :
    iris h =ᶠ[𝓝 x] fun _ => 0 :=
  (near_rad_lt hx).mono fun _ hy => iris_zero hh hy.le

lemma iris_open {h : ℝ} (hh : 0 < h) {x : Pt} (hx : 101/100 * h < rad x) :
    iris h =ᶠ[𝓝 x] fun _ => 1 :=
  (near_lt_rad hx).mono fun _ hy => iris_one hh hy.le

lemma sym_iris {G : Gauge} {h : ℋ ℝ} (hs : Ev (k⁻¹ ≤ h ∧ h ≤ 1)) (x : ℋ Pt) :
    G.Sym ⊤ (iris h) x (con k x) 1 := by
  by_cases hr : Ev (101/100 * h < rad x)
  · apply (Gauge.Sym.fixed 1).congr
    evt [hs, hr]
    exact iris_open ((inv_pos.mpr K.pos).trans_le hs.1) hr
  have hx : Ev (rad x ≤ 2 ∧ rho k x ≤ 3 * h) := by
    evt [Ev.not_iff.mpr hr, hs] with hr hs
    unfold rho
    price only [K.pos, hs, hr]
  refine Gauge.Drift.smoothTransition (Gauge.Sym.drift ?_)
  est [sym_rad_sq (rad_over₂ (G := G) K (Ev.and_iff.mp hx).1)]
  weigh [hx, radial K x]

/-! ## Optical estimates -/

section

variable {x : ℋ Pt} {A : ℋ CTenF} {r : ℋ ℝ}

lemma hes_signed (s) (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) :
    K.g.Dom (hes4 (signedTime s) x) (rho k x)⁻¹ :=
  ((sym_signed_grad hx s).to_hes (con_to_inv K x)).val.trans (by weigh)

lemma sym_osc (h : K.g.Sym ⊤ A x (con k x) r) (θ : ℋ ℝ) :
    K.g.Sym ⊤ (osc θ ∘ A) x (con k x) r := by
  unfold Function.comp osc realPart
  est
  weigh

lemma sym_quarter (h : K.g.Sym ⊤ A x (con k x) r) :
    K.g.Sym ⊤ (quarter A) x (con k x) r := by
  unfold quarter
  est
  weigh

/-- Jet approximation keeping only phase derivatives. -/
lemma carrier_error (hy : K.g.Sym ⊤ A x (con k x) r)
    (s) (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) :
    K.g.Dom (jet k (carrier k (signedTime s) A) x -
      oscJet (k * signedTime s x) (ray s x) (A x)) (r * k⁻¹ / rho k x) := by
  apply reshape
  · evt [bulk_pos hx, hy.uc 2 le_top] with hr h
    rewrite [← grad_signed s hr]
    exact jet_carrier (cAt_signed s hr) h K.pos.ne'
  have h := sym_osc hy (k * signedTime s x)
  have h' := sym_osc (sym_quarter hy) (k * signedTime s x)
  unfold bend
  est [h.con_grad.val, h.con_hes.val, h'.val, h'.con_grad.val,
    hes_signed s hx, (sym_signed_grad (G := K.g) hx s).val]
  weigh [radial K x]

end

lemma sym_v {G : Gauge} {x : ℋ Pt} {W : ℋ Twist} {q : ℋ ℝ}
    (hw : G.Sym ⊤ W x (con k x) q)
    (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) (s) :
    G.Sym ⊤ (W.v s) x (con k x) q := by
  unfold Twist.v
  est [sym_ray (G := G) hx s]
  weigh

namespace Table
variable {M : ℝ} {B : ℋ Plate} (t : Table K M B)
  {x : ℋ Pt} (hx : Ev (K.val⁻¹ ≤ rad x ∧ rad x ≤ 2))

include t

lemma speed (s) (y : ℋ Pt) :
    ordinary.Dom (B.W.dirV s y) 1 := by
  have h : Ev (‖B.W.dirV s y‖ ≤ 4) := t.ok.mono fun o => (o.small y).speed s
  weigh [h]

lemma gen (s) {G : Gauge} {f : ℋ (Pt → E)} {q : ℋ ℝ} (hd : G.Dom (grad4 f x) q) :
    G.Dom (B.W.gen s f x) q := by
  unfold Twist.gen
  est [Gauge.Dom.of_ordinary (G := G) (t.speed s x)]
  weigh

include hx

lemma v (s) :
    ordinary.Sym ⊤ (B.W.v s) x (con k x) (1 + ε / rad x) :=
  (sym_v (t.twist x) hx s).mono (by weigh [bulk hx])

lemma v_sharp (s) :
    K.g.Sym ⊤ (B.W.v s) x (con k x) (1 + ε ^ 2 / rad x) :=
  (sym_v (t.twist_sharp x) hx s).mono (by weigh [bulk hx])

lemma dirV (s) :
    ordinary.Sym ⊤ (B.W.dirV s) x (con k x) 1 := by
  unfold Twist.dirV
  est [sym_normal (G := ordinary) hx, sym_omega (G := ordinary) K (bulk_cap hx), t.v hx]
  weigh [bulk hx]

end Table

/-! ## Principal coefficient and first-order remainder -/

lemma RadSupp.away {A : Type} [Zero A] {r : ℝ} {u : Pt → A} (h : RadSupp r u)
    {x} (hx : r < rad x) : u =ᶠ[𝓝 x] fun _ => 0 :=
  (near_lt_rad hx).mono fun y hy => h y hy

lemma G_supp {r : ℝ} {W : Twist} (h : RadSupp r W) :
    RadSupp r (fun x => W.G x - flat) := by
  intro x hx
  apply sub_eq_zero.mpr
  ext i j
  simp [Twist.G, outrigger, h x hx]

lemma low_supp {r : ℝ} {W : Twist} {c : Robust.Drift IdS} (hw : RadSupp r W) (hc : RadSupp r c) :
    RadSupp r (low W.G c) := by
  intro x hx
  have hf : W.G =ᶠ[𝓝 x] fun _ => flat := by
    filter_upwards [(G_supp hw).away hx] with y hy using sub_eq_zero.mp hy
  funext j
  simp [low, pd_congr _ hf, pd_const, hc x hx]

lemma sym_turn_global {G : Gauge} {x : ℋ Pt} {f : ℋ (Pt → E)} {r : ℋ ℝ}
    (h : G.Sym ⊤ f x (con k x) r) (hs : Ev (RadSupp 1 f)) (m) :
    G.Sym ⊤ (turn m f) x (con k x) r := by
  by_cases hx : Ev (rad x ≤ 2)
  · exact sym_turn h hx m
  apply Gauge.Sym.zero.congr
  evt [hs, Ev.not_iff.mpr hx] with hs hx
  have hx : 1 < rad x := by price only [hx]
  filter_upwards [near_lt_rad hx] with y hy
  exact (turn_congr _ (hs.away hy)).trans (turn_const ..)

lemma grad_sub_const (u : Pt → E) (c : E) :
    grad4 (fun x => u x - c) = grad4 u := by
  funext x i; simp [grad4, pd, fderiv_sub_const]

lemma sym_grad_shift {g : Gauge} {x : ℋ Pt} {u : ℋ (Pt → E)} {r : ℋ ℝ} {c : ℋ E}
    (h : g.Sym ⊤ (fun y => u y - c) x (con k x) r) :
    g.Sym ⊤ (grad4 u) x (con k x) (r / rho k x) := by
  simpa only [grad_sub_const, div_eq_mul_inv] using h.con_grad

section
variable {g : Gauge} {x : ℋ Pt} {α : ℋ ℝ} {W : ℋ Twist}

lemma sym_G_dev (hα : Ev (0 ≤ α)) (hw : g.Sym ⊤ W x (con k x) (1 + α / rho k x))
    (hs : Ev (RadSupp 1 W) ∨ Ev (rad x ≤ 2)) :
    g.Sym ⊤ (fun y => W.G y - flat) x (con k x) (rho k x + α) := by
  by_cases hx : Ev (rad x ≤ 2)
  · simp only [Twist.G, add_sub_cancel_left]
    unfold outrigger
    est [sym_omega (G := g) K hx]
    weigh [radial K x, hα]
  · apply Gauge.Sym.zero.congr
    evt [hs.resolve_right hx, Ev.not_iff.mpr hx] with hs hx
    exact (G_supp hs).away (by price only [hx])

lemma sym_low {s : ℋ ℝ} {G : ℋ Princip} {c : ℋ (Robust.Drift IdS)}
    (hd : g.Sym ⊤ (grad4 G) x (con k x) s)
    (hc : g.Sym ⊤ c x (con k x) s) :
    g.Sym ⊤ (low G c) x (con k x) s := by
  have hp (i) : g.Sym ⊤ (pd i G) x (con k x) s := hd.apply i
  unfold low
  est
  weigh

end

namespace Table
variable {M : ℝ} {B : ℋ Plate} (t : Table K M B)
include t

lemma W_supp : Ev (RadSupp 1 B.W) := t.ok.mono (·.twist_supp)

lemma G_dev (x : ℋ Pt) :
    ordinary.Sym ⊤ (fun y => B.W.G y - flat) x (con k x) (rho k x + ε) :=
  sym_G_dev (by weigh) (t.twist x) (.inl t.W_supp)

lemma G (x : ℋ Pt) :
    ordinary.Sym ⊤ B.W.G x (con k x) 1 := by
  have h := ((t.G_dev x).mono (t := 1) (by weigh [radial K x])).add (.fixed flat)
  simpa only [sub_add_cancel] using h

lemma dG (x : ℋ Pt) :
    ordinary.Sym ⊤ (grad4 B.W.G) x (con k x) (1 + ε / rho k x) :=
  (sym_grad_shift (t.G_dev x)).mono (by weigh [radial K x])

lemma lower (x : ℋ Pt) :
    ordinary.Sym ⊤ (low B.W.G B.c) x (con k x) (1 + ε / rho k x) :=
  sym_low (t.dG x) ((t.drift x).mono (by weigh [radial K x]))

lemma lower_sharp (x : ℋ Pt) :
    K.g.Sym ⊤ (low B.W.G B.c) x (con k x) (1 + ε ^ 2 / rho k x) := by
  have h := sym_G_dev (by weigh) (t.twist_sharp x) (.inl t.W_supp)
  exact sym_low ((sym_grad_shift h).mono (by weigh [radial K x]))
    ((t.drift x).of_ordinary.mono (by weigh [radial K x]))

lemma turn_low (m) (x : ℋ Pt) :
    ordinary.Dom (turn m (low B.W.G B.c) x) (1 + ε / rho k x) := by
  have hs : Ev (RadSupp 1 (low B.W.G B.c)) :=
    t.ok.mono fun h => low_supp h.twist_supp h.drift_supp
  exact (sym_turn_global (t.lower x) hs m).val

lemma torque_bound (m) (x : ℋ Pt) :
    ordinary.Dom (torque m B.W x) (1 + ε / rho k x) := by
  unfold torque
  est [(sym_turn_global (t.twist x) t.W_supp m).val, (t.twist x).val]
  weigh

lemma gap_low (x : ℋ Pt) :
    ordinary.Dom (gap k (low B.W.G B.c) x) (k⁻¹ * (1 + ε / rho k x)) :=
  (con_gap k (s := fun r => 1 + ε / r) t.lower x).val

lemma gap_W (x : ℋ Pt) :
    ordinary.Dom (gap k B.W x) (k⁻¹ * (1 + ε / rho k x)) :=
  (con_gap k (s := fun r => 1 + ε / r) t.twist x).val

end Table

/-! ## Commutator bounds -/

lemma dom_turn_grad {g : Gauge} {x : ℋ Pt} {u : ℋ (Pt → E)} {r : ℋ ℝ}
    (m : Rot) (hu : Ev (CAt 2 u x))
    (hu' : g.Dom (grad4 u x) r) (hv : g.Dom (grad4 (turn m u) x) r) :
    g.Dom (turn m (grad4 u) x) r := by
  refine .pi fun i => ?_
  apply reshape
  · evt [hu]
    rw [turn_grad m hu, turn_pd m hu]
  est
  weigh

namespace Table
variable {M : ℝ} {B : ℋ Plate} (t : Table K M B)
  {g : Gauge} {x : ℋ Pt} {u : ℋ TenF} {r s : ℋ ℝ}
include t

lemma principal_bound (hu : Ev (Smooth u))
    (hq : g.Dom (B.Q₀ u x) r)
    (hd : g.Dom (grad4 u x) s) (hs : g.Dom ((1 + ε / rho k x) * s) r) :
    g.Dom (principal B.W.G u x) r := by
  apply reshape
  · evt [t.ok, hu] with ok hu
    exact sub_eq_iff_eq_add.mpr (congrFun (ok.Q₀_eq hu) x) |>.symm
  est [Gauge.Dom.of_ordinary (G := g) (t.lower x).val]
  weigh [hs]

/-- Pointwise estimate for the rotated equation with feedback.
Constant-loss coefficient `1 + ε / rho` is just right for the
energy estimate. See also `gap_low` and `gap_W` giving the same
bound with factor `k⁻¹` for the coefficients in `gap_comm`. -/
lemma principal_turn_bound (m) (hu : Ev (Smooth u))
    (hq : ordinary.Dom (turn m (B.Q₀ u) x) r)
    (hd : ordinary.Dom (grad4 u x) s)
    (ht : ∀ n, ordinary.Dom (grad4 (turn n u) x) s)
    (hs : ordinary.Dom ((1 + ε / rho k x) * s) r) :
    ordinary.Dom (principal B.W.G (turn m u) x) r := by
  apply reshape
  · evt [t.ok, hu] with ok hu
    exact ok.principal_turn m hu x
  unfold touch
  have h (n) : ordinary.Dom (turn n (grad4 u) x) s :=
    dom_turn_grad n (by evt [hu]; est) hd (ht n)
  est [t.torque_bound m x, t.turn_low m x, (t.lower x).val]
  weigh [hs]

end Table

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
