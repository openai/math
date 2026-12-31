module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase.RigMPotentialPhaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase.RigMPotentialPhaseSweep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Quadratic jump via Raychaudhuri (Mp1)

We show that for the two phases, the first coefficients agree
and the second-coefficient jump is exactly the potential.

The Raychaudhuri calculation is perturbative. We derive an
off-shell identity and pass to limits through second order,
needing neither parameter derivatives nor exact solutions.

Sign and organization:

* Off-shell identity `Ray.div_accel`, in matrix notation in
  coordinates. The source down the line will involve the ordinary
  trace of the square (no need to introduce screen spaces at this
  stage).
* In `Line`, metric η + a h(a), optical function −U + a u(a)
  (i.e., minus the phase); each truncated through quadratic order.
  Gradient k and its covariant derivative B; θ is the trace of B.
  There is an exact expansion B = a B₁ + a² B₂(a). Everything
  needed is regular as a → 0 (here we work pointwise in the limit).
* `Valid.eq` is the off-shell identity divided by a, with all
  would-be second-order terms collected as `obstruction`. Taking
  a → 0 gives `first_transport`; after knowing that θ₁ vanishes
  identically, we divide once more to get `second_transport`.
* With past and future ends (`Pair`), we identify u₁ of both ends
  via Poisson uniqueness, using `PotentialTheory`. Then apply
  uniqueness again at second order. This proves `Pair.jump`, the
  Poisson rule of Mp1.2 for these coefficients.
* Finally we apply to the data. Though ordinary
  decay is needed for this, not just nonstandard scale estimates,
  previous estimates have room for such a conclusion (small powers
  of space-radius can pay for any sub-power losses at infinity).
  This gives the outstanding hypothesis `Link` there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase

set_option autoImplicit false

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix
namespace Ray
open SmoothBranching.Extensions

open Coord Profile EAlg _root_.Filter _root_.Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff Topology

open scoped FastInstances.Normed
sb_fix_matrix

/-! ## An off-shell identity -/

abbrev Vec := V 4
abbrev Sq := Mat 4 4
abbrev Form := Vec → Sq
abbrev Field := Vec → Vec
abbrev Dm := Vec →L[ℝ] Sq
abbrev e (i : Fin 4) : Vec := Pi.single i 1

/-- Connection matrices along coordinate directions. -/
def Γ (g : Form) (i : Fin 4) (x : Vec) : Sq :=
  .of fun j l => christ g x j i l

/-- Covariant derivative of a vector field. -/
def B (g : Form) (k : Field) (x : Vec) : Sq :=
  .of fun j i => (pd i k x + Γ g i x *ᵥ k x) j

def θ (g : Form) (k : Field) (x : Vec) : ℝ :=
  trace (B g k x)

/-- Connection matrix with index lowered. -/
def low (d : Dm) (i : Fin 4) : Sq :=
  .of fun j l => (d (e i) l j + d (e l) i j - d (e j) i l) / 2

/-- Connection contribution to lowered Hessian. -/
def warp (d : Dm) (k : Vec) : Sq :=
  .of fun i j => (d k i j - (d (e i) *ᵥ k) j - (d (e j) *ᵥ k) i) / 2

section
variable {g : Form} {k : Field} {x : Vec}

lemma app_e (m : Sq) (j i : Fin 4) : (m *ᵥ e i) j = m j i := by simp [e]

lemma B_e (i : Fin 4) :
    B g k x *ᵥ e i = pd i k x + Γ g i x *ᵥ k x :=
  funext fun _ => app_e ..

private lemma dk (hk : ContDiffAt ℝ 2 k x) : DifferentiableAt ℝ k x :=
  hk.differentiableAt (by decide)
private lemma dpk (hk : ContDiffAt ℝ 2 k x) (i) : DifferentiableAt ℝ (pd i k) x :=
  (hk.pd (m := 1) i (by decide)).differentiableAt one_ne_zero

private lemma dc (hg : IsMetricAt 2 g x) : DifferentiableAt ℝ (christ g) x :=
  ((hg.contDiffAt.tendsCAt (l := pure ())).christ (k := 1)
    (by decide) hg.det_ne).contDiffAt.differentiableAt one_ne_zero

lemma dΓ (hg : IsMetricAt 2 g x) (i) : DifferentiableAt ℝ (Γ g i) x :=
  differentiableAt_matrix.mpr fun j l => differentiableAt_pi.mp
    (differentiableAt_pi.mp (differentiableAt_pi.mp (dc hg) j) i) l

lemma dB (hg : IsMetricAt 2 g x) (hk : ContDiffAt ℝ 2 k x) :
    DifferentiableAt ℝ (B g k) x :=
  differentiableAt_matrix.mpr fun j i =>
    differentiableAt_pi.mp ((dpk hk i).add ((dΓ hg i).matrix_mulVec (dk hk))) j

lemma pd_B (hg : IsMetricAt 2 g x) (hk : ContDiffAt ℝ 2 k x) (i j) :
    pd i (B g k) x *ᵥ e j =
      pd i (pd j k) x + (pd i (Γ g j) x *ᵥ k x + Γ g j x *ᵥ pd i k x) := by
  have h := pd_matrix_mulVec (d := i) (dB hg hk) (g := fun _ => e j) (differentiableAt_const _)
  simp only [B_e, pd_const, mulVec_zero, add_zero] at h
  rw [← h, pd_fun_add (dpk hk j) ((dΓ hg j).matrix_mulVec (dk hk)),
    pd_matrix_mulVec (dΓ hg j) (dk hk)]

def R (g : Form) (x : Vec) (i j : Fin 4) : Sq :=
  pd i (Γ g j) x - pd j (Γ g i) x + (Γ g i x * Γ g j x - Γ g j x * Γ g i x)

lemma R_apply (hg : IsMetricAt 2 g x) (i j l m) :
    R g x i j l m = riemannUp g x l m i j := by
  have eq (i j : Fin 4) : pd i (Γ g j) x l m = pd i (christ g) x l j m := by
    rw [← pd_matrix_elem (dΓ hg j)]
    have h₁ := differentiableAt_pi.mp (dc hg) l
    have h₂ := differentiableAt_pi.mp h₁ j
    rw [← pd_apply (dc hg) l, ← pd_apply h₁ j, ← pd_apply h₂ m]
    rfl
  simp only [R, Matrix.add_apply, Matrix.sub_apply, eq, riemannUp, mul_apply, Finset.sum_sub_distrib]
  rfl

def DB (g : Form) (k : Field) (x : Vec) (i : Fin 4) : Sq :=
  pd i (B g k) x + Γ g i x * B g k x - B g k x * Γ g i x

lemma Γ_symm (hg : IsMetricAt 2 g x) (i j) :
    Γ g i x *ᵥ e j = Γ g j x *ᵥ e i := by
  funext l
  rw [app_e, app_e]
  simp only [Γ, of_apply, christ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_comm, (pd_symm hg.eventually_isSymm a).apply j i]

lemma curl_DB (hg : IsMetricAt 2 g x) (hk : ContDiffAt ℝ 2 k x) (i j) :
    DB g k x i *ᵥ e j = DB g k x j *ᵥ e i + R g x i j *ᵥ k x := by
  simp only [DB, R, add_mulVec, sub_mulVec, ← mulVec_mulVec, pd_B hg hk, B_e, mulVec_add]
  rw [pd_comm hk i j, Γ_symm hg i j]
  abel

lemma B_accel (hg : IsMetricAt 2 g x) (hk : ContDiffAt ℝ 2 k x) (i) :
    B g (fun y => B g k y *ᵥ k y) x *ᵥ e i =
      DB g k x i *ᵥ k x + (B g k x * B g k x) *ᵥ e i := by
  rw [B_e, pd_matrix_mulVec (dB hg hk) (dk hk), DB]
  simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, B_e, mulVec_add]
  abel

abbrev tr : Sq →L[ℝ] ℝ := (traceLinearMap _ _ _).toContinuousLinearMap

lemma trace_DB (hg : IsMetricAt 2 g x) (hk : ContDiffAt ℝ 2 k x) (i) :
    trace (DB g k x i) = pd i (θ g k) x := by
  rw [DB, trace_sub, trace_add, trace_mul_comm, add_sub_cancel_right]
  change _ = fderiv ℝ (tr ∘ B g k) x (e i)
  rw [fderiv_comp x tr.differentiableAt (dB hg hk), tr.fderiv]
  rfl

lemma div_DB (hg : IsMetricAt 2 g x) (hk : ContDiffAt ℝ 2 k x) (j) :
    ∑ i, DB g k x i i j = pd j (θ g k) x + ((ricci g x)ᵀ *ᵥ k x) j := by
  have h (i : Fin 4) := congrFun (curl_DB hg hk i j) i
  simp only [Pi.add_apply, app_e] at h
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← trace_DB hg hk]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply, ricci, of_apply, R_apply hg, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem div_accel (hg : IsMetricAt 2 g x) (hk : ContDiffAt ℝ 2 k x) :
    θ g (fun y => B g k y *ᵥ k y) x =
      fderiv ℝ (θ g k) x (k x) + bil (ricci g x) (k x) (k x) +
      trace (B g k x * B g k x) := by
  have h (i : Fin 4) := congrFun (B_accel hg hk i) i
  simp only [Pi.add_apply, app_e] at h
  rw [θ]
  simp only [trace, diag_apply, h]
  rw [Finset.sum_add_distrib]
  congr 1
  change ∑ i, ∑ j, DB g k x i i j * k x j = _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, div_DB hg hk]
  rw [← bil_transpose, fderiv_apply_eq_sum_pd, bil, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, ← mul_add, mul_comm]

lemma lower (hg : IsMetricAt 2 g x) (i) :
    g x * Γ g i x = low (fderiv ℝ g x) i := by
  have eq : Γ g i x = (g x)⁻¹ * low (fderiv ℝ g x) i := by
    ext j l
    rw [mul_apply]
    simp only [Γ, of_apply, christ, low, pd, e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [eq, ← mul_assoc, mul_nonsing_inv _ hg.isUnit_det, one_mul]

lemma dg (hg : IsMetricAt 2 g x) (j) :
    pd j g x = low (fderiv ℝ g x) j + (low (fderiv ℝ g x) j)ᵀ := by
  ext i l
  have h := (fderiv_symm hg.eventually_isSymm (e j)).apply i l
  simp only [low, of_apply, Matrix.add_apply, transpose_apply]
  rw [h]
  change fderiv ℝ g x (e j) i l = _
  ring

lemma warp_e (hg : IsMetricAt 2 g x) (j) (v : Vec) :
    warp (fderiv ℝ g x) v *ᵥ e j = -((low (fderiv ℝ g x) j)ᵀ *ᵥ v) := by
  funext i
  rw [app_e]
  simp only [warp, of_apply, Pi.neg_apply, mulVec, dotProduct, transpose_apply, low]
  rw [fderiv_apply_eq_sum_pd g x v, Matrix.sum_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, show pd l g x = fderiv ℝ g x (e l) from rfl,
    (fderiv_symm hg.eventually_isSymm (e l)).apply j i]
  ring

variable {u : Vec → ℝ}

lemma hessian_e (hu : ContDiffAt ℝ 2 u x) (j) :
    hessian u x *ᵥ e j = pd j (grad u) x := by
  funext i
  rw [app_e, ← pd_apply ((hu.grad (k := 1) (by decide)).differentiableAt one_ne_zero)]
  exact pd_comm hu i j

lemma lower_B (hg : IsMetricAt 2 g x) (hk : DifferentiableAt ℝ k x)
    (hu : ContDiffAt ℝ 2 u x) (hc : (fun y => g y *ᵥ k y) =ᶠ[𝓝 x] grad u) :
    g x * B g k x = hessian u x + warp (fderiv ℝ g x) (k x) := by
  ext i j
  rw [← app_e (_ * _), ← app_e (_ + _)]
  refine congrFun ?_ i
  rw [← mulVec_mulVec, B_e, mulVec_add, mulVec_mulVec, lower hg,
    add_mulVec, warp_e hg, hessian_e hu, ← hc.pd_eq,
    pd_matrix_mulVec (hg.contDiffAt.differentiableAt (by decide)) hk, dg hg, add_mulVec]
  abel

lemma symm_B (hg : IsMetricAt 2 g x) (hk : DifferentiableAt ℝ k x)
    (hu : ContDiffAt ℝ 2 u x) (hc : (fun y => g y *ᵥ k y) =ᶠ[𝓝 x] grad u) :
    (g x * B g k x).IsSymm := by
  rw [lower_B hg hk hu hc]
  apply IsSymm.add
  · ext i j; exact pd_comm hu j i
  · ext i j
    simp only [transpose_apply, warp, of_apply]
    rw [(fderiv_symm hg.eventually_isSymm (k x)).apply i j, sub_right_comm]

lemma dot_low_swap (m : Sq) (z : Vec) :
    z ⬝ᵥ mᵀ *ᵥ z = z ⬝ᵥ m *ᵥ z := bil_transpose m z z

lemma dot_swap {m : Sq} (h : m.IsSymm) (v w : Vec) :
    v ⬝ᵥ m *ᵥ w = w ⬝ᵥ m *ᵥ v := by
  have t := bil_transpose m v w; rw [h] at t; exact t

lemma pd_norm (hg : IsMetricAt 2 g x) (hk : DifferentiableAt ℝ k x) (i) :
    pd i (fun y => k y ⬝ᵥ g y *ᵥ k y) x = 2 * (k x ⬝ᵥ (g x * B g k x) *ᵥ e i) := by
  have h := hg.contDiffAt.differentiableAt (by decide)
  rw [pd_dotProduct hk (h.matrix_mulVec hk), pd_matrix_mulVec h hk,
    dg hg, add_mulVec, dotProduct_add, dotProduct_add, dot_low_swap,
    ← mulVec_mulVec, B_e, mulVec_add, mulVec_mulVec, lower hg, dotProduct_add,
    dot_swap hg.isSymm (pd i k x)]
  ring

lemma accel (hg : IsMetricAt 2 g x) (hk : DifferentiableAt ℝ k x)
    (hu : ContDiffAt ℝ 2 u x) (hc : (fun y => g y *ᵥ k y) =ᶠ[𝓝 x] grad u)
    {eik : Vec → ℝ} (he : eik =ᶠ[𝓝 x] (fun y => k y ⬝ᵥ g y *ᵥ k y)) :
    B g k x *ᵥ k x = (g x)⁻¹ *ᵥ ((2 : ℝ)⁻¹ • grad eik x) := by
  have eq : (2 : ℝ)⁻¹ • grad eik x = (g x * B g k x) *ᵥ k x := by
    funext i
    change 2⁻¹ * pd i eik x = _
    rw [he.pd_eq, pd_norm hg hk, inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0),
        dot_swap (symm_B hg hk hu hc)]
    simp [e]
  rw [eq, mulVec_mulVec, ← mul_assoc, nonsing_inv_mul _ hg.isUnit_det, one_mul]

lemma θ_congr {k' : Field} (h : k =ᶠ[𝓝 x] k') : θ g k x = θ g k' x := by
  simp only [θ, B, h.pd_eq, h.eq_of_nhds]

lemma θ_smul (a : ℝ) : θ g (a • k) x = a * θ g k x := by
  have eq : B g (a • k) x = a • B g k x := by
    ext i j
    rw [Matrix.smul_apply, ← app_e (B _ _ _), ← app_e (B _ _ _), B_e, B_e, Pi.smul_apply, mulVec_smul]
    rw [pd, fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply, ← smul_add]
    rfl
  rw [θ, eq, trace_smul]
  rfl

end

/-! ## Assembling Taylor coefficients -/

abbrev Scalar := Vec → ℝ
abbrev J : (Vec →L[ℝ] Vec) →L[ℝ] Sq := (matCL 4 4).symm

def Hess (u : Scalar) (x : Vec) : Sq := J (fderiv ℝ (grad u) x)

section
variable {u v : Scalar} {x : Vec}

lemma hessian_eq (hu : ContDiffAt ℝ 2 u x) : hessian u x = Hess u x := by
  ext i j
  rw [← app_e (hessian _ _), hessian_e hu]
  rfl

lemma Hess_smul (a : ℝ) : Hess (a • u) x = a • Hess u x := by
  rw [Hess, show grad (a • u) = a • grad u from funext (grad_smul a u),
    fderiv_const_smul_field, Pi.smul_apply, map_smul]
  rfl

lemma dgrad (hu : ContDiff ℝ 2 u) : DifferentiableAt ℝ (grad u) x :=
  (hu.contDiffAt.grad (k := 1) (by decide)).differentiableAt one_ne_zero

lemma Hess_sub (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    Hess (u - v) x = Hess u x - Hess v x := by
  have e : grad (u - v) = grad u - grad v := funext fun _ =>
    grad_sub (hu.contDiffAt.differentiableAt (by decide)) (hv.contDiffAt.differentiableAt (by decide))
  rw [Hess, e, fderiv_sub (dgrad hu) (dgrad hv), map_sub]
  rfl

lemma Hess_add (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    Hess (u + v) x = Hess u x + Hess v x :=
  sub_eq_iff_eq_add.mp (by rw [← Hess_sub (u := u + v) (hu.add hv) hv, add_sub_cancel_right])

lemma Hess_U (n : V 3) : Hess (U n) x = 0 := by
  rw [Hess, funext (grad_U n), fderiv_fun_const, Pi.zero_apply, map_zero]

end

def warpLin (d : Dm) : Vec →L[ℝ] Sq :=
  LinearMap.toContinuousLinearMap {
    toFun := warp d
    map_add' v w := by
      ext i j
      simp only [warp, of_apply, map_add, mulVec_add, Matrix.add_apply, Pi.add_apply]
      ring
    map_smul' a v := by
      ext i j
      simp only [warp, of_apply, map_smul, mulVec_smul, Matrix.smul_apply, Pi.smul_apply,
        RingHom.id_apply, smul_eq_mul]
      ring }

def W : Dm →L[ℝ] Vec →L[ℝ] Sq :=
  LinearMap.toContinuousLinearMap {
    toFun := warpLin
    map_add' d d' := by
      refine ContinuousLinearMap.ext fun v => ?_
      change warp (d + d') v = warp d v + warp d' v
      ext i j
      simp only [warp, of_apply, _root_.add_apply, add_mulVec, Matrix.add_apply, Pi.add_apply]
      ring
    map_smul' a d := by
      refine ContinuousLinearMap.ext fun v => ?_
      change warp (a • d) v = a • warp d v
      ext i j
      simp only [warp, of_apply, _root_.smul_apply, smul_mulVec, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul]
      ring }

local notation "η" => eta 4

/-- Two Taylor coefficients of a metric and an optical function
(the latter has leading term minus the plane phase). -/
structure Line where
  n : V 3
  h₁ : Form
  h₂ : Form
  u₁ : Scalar
  u₂ : Scalar

namespace Line
variable (s : Line)

abbrev l := L s.n

def h (a : ℝ) := s.h₁ + a • s.h₂

def u (a : ℝ) := s.u₁ + a • s.u₂

def g (a : ℝ) (x : Vec) := η + a • s.h a x

def phase (a : ℝ) := a • s.u a - U s.n

def p (a : ℝ) (x : Vec) := grad (s.u a) x - s.h a x *ᵥ s.l

def v (a : ℝ) (x : Vec) := (s.g a x)⁻¹ *ᵥ s.p a x

def k (a : ℝ) (x : Vec) := s.l + a • s.v a x

def B₁ (x : Vec) :=
  η * (Hess s.u₁ x + W (fderiv ℝ s.h₁ x) s.l)

def B₂ (a : ℝ) (x : Vec) :=
  (s.g a x)⁻¹ *
    (Hess s.u₂ x + W (fderiv ℝ s.h₂ x) s.l +
     W (fderiv ℝ (s.h a) x) (s.v a x) - s.h a x * s.B₁ x)

def θ₁ (x : Vec) := trace (s.B₁ x)

def θ₂ (a : ℝ) (x : Vec) := trace (s.B₂ a x)

def err (a : ℝ) (x : Vec) :=
  s.p a x ⬝ᵥ s.v a x - s.p 0 x ⬝ᵥ s.v 0 x

def acc (a : ℝ) (x : Vec) :=
  (s.g a x)⁻¹ *ᵥ ((2 : ℝ)⁻¹ • grad (s.err a) x)

@[simp] lemma g_zero (x) : s.g 0 x = η := by simp [g]
@[simp] lemma h_zero : s.h 0 = s.h₁ := by simp [h]
@[simp] lemma u_zero : s.u 0 = s.u₁ := by simp [u]
@[simp] lemma k_zero (x) : s.k 0 x = s.l := by simp [k]
lemma acc_zero : s.acc 0 = 0 := by
  have e : s.err 0 = fun _ => 0 := funext fun _ => sub_self _
  funext x
  simp [acc, e, grad_row]

structure Valid : Prop where
  unit : rad s.n = 1
  h₁ : ContDiff ℝ 2 s.h₁
  h₂ : ContDiff ℝ 2 s.h₂
  u₁ : ContDiff ℝ 3 s.u₁
  u₂ : ContDiff ℝ 3 s.u₂
  symm (a x) : (s.g a x).IsSymm
  vac (x) : (fun a => ricci (s.g a) x) =o[𝓝 0] (fun a => a^2)
  first (x) : fderiv ℝ s.u₁ x s.l = bil (s.h₁ x) s.l s.l / 2
  second (x) :
    fderiv ℝ s.u₂ x s.l = (bil (s.h₂ x) s.l s.l - s.p 0 x ⬝ᵥ s.v 0 x) / 2

/-! ### Regularity in the limit -/

abbrev lim0 := 𝓝[≠] (0 : ℝ)

lemma slot : Tendsto (fun a => a) lim0 (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

abbrev TC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ∞ω) (f : ℝ → Vec → E) (x : Vec) :=
  TendsCAt j lim0 f (f 0) x

lemma tc_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ∞ω} {f : ℝ → Vec → E} {x : Vec} (h : TC j f x) (hj : j ≠ ∞) :
    ∀ᶠ a in lim0, ContDiffAt ℝ j (f a) x :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually (h.eventually_contDiffAt le_rfl hj)

namespace Valid
variable {s} (hs : s.Valid) (x : Vec)
include hs

lemma th : TC 2 s.h x :=
  hs.h₁.contDiffAt.tendsCAt.add ((tendsCAt_const slot).smul hs.h₂.contDiffAt.tendsCAt)

lemma tu : TC 3 s.u x :=
  hs.u₁.contDiffAt.tendsCAt.add ((tendsCAt_const slot).smul hs.u₂.contDiffAt.tendsCAt)

lemma tg : TC 2 s.g x :=
  tendsCAt_fixed.add ((tendsCAt_const slot).smul (hs.th x))

omit hs in
lemma det : (s.g 0 x).det ≠ 0 := by rw [g_zero, det_eta]; norm_num

lemma tinv : TC 2 (fun a y => (s.g a y)⁻¹) x :=
  (hs.tg x).post (contDiffAt_matrix_inv (det x))

lemma tp : TC 2 s.p x :=
  (((hs.tu x).fderiv_right (by decide)).clm row).sub
    (((hs.th x).clm mulVecB).clm_apply (tendsCAt_fixed (c := s.l)))

lemma tv : TC 2 s.v x :=
  ((hs.tinv x).clm mulVecB).clm_apply (hs.tp x)

lemma tk : TC 2 s.k x :=
  tendsCAt_fixed.add ((tendsCAt_const slot).smul (hs.tv x))

lemma t_err : TC 2 s.err x :=
  let a := ((hs.tp x).clm dotProductB).clm_apply (hs.tv x)
  a.sub a.contDiffAt.tendsCAt

lemma t_acc : TC 1 s.acc x :=
  (((hs.tinv x).of_le (by decide)).clm mulVecB).clm_apply
    ((tendsCAt_fixed (c := (2:ℝ)⁻¹)).smul (((hs.t_err x).fderiv_right (by decide)).clm row))

omit hs in
lemma initial {u : Scalar} {h : Form} (l : Vec) (hu : ContDiff ℝ 3 u) (hh : ContDiff ℝ 2 h) :
    TC 1 (fun _ y => Hess u y + W (fderiv ℝ h y) l) x :=
  ((((hu.contDiffAt.grad (k := 2) (by decide)).tendsCAt).fderiv_right (by decide)).clm J).add
    (((hh.contDiffAt.tendsCAt.fderiv_right (by decide)).clm W).clm_apply tendsCAt_fixed)

lemma t_B₁ : TC 1 (fun _ => s.B₁) x :=
  (initial x s.l hs.u₁ hs.h₁).clm (matrixMulB η)

lemma t_B₂ : TC 1 s.B₂ x :=
  (((hs.tinv x).of_le (by decide)).clm matrixMulB).clm_apply
    (((initial x s.l hs.u₂ hs.h₂).add
      ((((hs.th x).fderiv_right (by decide)).clm W).clm_apply
        ((hs.tv x).of_le (by decide)))).sub
      ((((hs.th x).of_le (by decide)).clm matrixMulB).clm_apply (hs.t_B₁ x)))

lemma t_θ₂ : TC 1 s.θ₂ x := (hs.t_B₂ x).clm tr

lemma dθ₁ : DifferentiableAt ℝ s.θ₁ x :=
  ((hs.t_B₁ x).clm tr).contDiffAt.differentiableAt one_ne_zero

lemma dθ₂ : DifferentiableAt ℝ (s.θ₂ 0) x :=
  (hs.t_θ₂ x).contDiffAt.differentiableAt one_ne_zero

/-! ### Coefficient identities -/

variable {x} {a : ℝ}

lemma d₁ : DifferentiableAt ℝ s.u₁ x :=
  hs.u₁.contDiffAt.differentiableAt (by decide)

lemma d₂ : DifferentiableAt ℝ s.u₂ x :=
  hs.u₂.contDiffAt.differentiableAt (by decide)

lemma cu : ContDiff ℝ 2 (s.u a) :=
  (hs.u₁.add (hs.u₂.const_smul a)).of_le (by decide)

lemma cphase : ContDiff ℝ 2 (s.phase a) :=
  (hs.cu.const_smul a).sub (cd_U _)

variable (hg : IsMetricAt 2 (s.g a) x)
include hg

omit hs in
lemma gv : s.g a x *ᵥ s.v a x = s.p a x := by
  rw [v, mulVec_mulVec, mul_nonsing_inv _ hg.isUnit_det, one_mulVec]

lemma gk : s.g a x *ᵥ s.k a x = grad (s.phase a) x := by
  rw [k, mulVec_add, mulVec_smul, gv hg, p, g, add_mulVec, smul_mulVec, l, eta_L,
    phase, grad_sub (((hs.cu (a := a)).contDiffAt.differentiableAt (by decide)).const_smul a)
      (diff_U ..), grad_smul, grad_U, smul_sub]
  abel

lemma grad_eq : (fun y => s.g a y *ᵥ s.k a y) =ᶠ[𝓝 x] grad (s.phase a) :=
  (hg.eventually (by decide)).mono fun _ => hs.gk

lemma energy_eq :
    s.k a x ⬝ᵥ s.g a x *ᵥ s.k a x = a^2 * s.err a x := by
  rw [k, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul, gv hg, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_smul,
    dot_swap hg.isSymm (s.v a x), gv hg, dotProduct_comm (s.v a x)]
  have pl : s.l ⬝ᵥ s.p a x =
      (bil (s.h₁ x) s.l s.l + a * (bil (s.h₂ x) s.l s.l - s.p 0 x ⬝ᵥ s.v 0 x)) / 2 -
      bil (s.h a x) s.l s.l := by
    rw [p, dotProduct_sub, dotProduct_comm s.l (grad _ _), grad_dot, u,
      fderiv_add hs.d₁ (hs.d₂.const_smul a), fderiv_const_smul_field,
      Pi.smul_apply, _root_.add_apply, _root_.smul_apply, hs.first, hs.second, smul_eq_mul]
    unfold bil
    ring
  have null : s.l ⬝ᵥ η *ᵥ s.l = 0 := L_null hs.unit
  rw [pl, g, add_mulVec, dotProduct_add, null, err]
  simp only [h, Pi.add_apply, Pi.smul_apply, bil, smul_mulVec, add_mulVec,
    dotProduct_smul, dotProduct_add, smul_eq_mul]
  ring

omit hg in
lemma warp_eq :
    W (fderiv ℝ (s.g a) x) (s.k a x) =
      a • (W (fderiv ℝ s.h₁ x) s.l +
        a • (W (fderiv ℝ s.h₂ x) s.l + W (fderiv ℝ (s.h a) x) (s.v a x))) := by
  have dg : fderiv ℝ (s.g a) x = a • fderiv ℝ (s.h a) x := by
    unfold g
    rw [fderiv_const_add]
    change fderiv ℝ (a • s.h a) x = _
    rw [fderiv_const_smul_field, Pi.smul_apply]
  rw [dg, map_smul, _root_.smul_apply, k, map_add, map_smul, smul_add a (W (fderiv ℝ s.h₂ x) s.l),
    ← add_assoc]
  have dh : fderiv ℝ (s.h a) x = fderiv ℝ s.h₁ x + a • fderiv ℝ s.h₂ x := by
    have d := hs.h₁.contDiffAt (x := x) |>.differentiableAt (by decide)
    have d' := hs.h₂.contDiffAt (x := x) |>.differentiableAt (by decide)
    rw [h, fderiv_add d (d'.const_smul a), fderiv_const_smul_field, Pi.smul_apply]
  rw [dh, map_add, map_smul, _root_.add_apply, _root_.smul_apply]

variable (hk : ContDiffAt ℝ 2 (s.k a) x)
include hk

lemma B_eq :
    B (s.g a) (s.k a) x = a • (s.B₁ x + a • s.B₂ a x) := by
  have hess : hessian (s.phase a) x = a • (Hess s.u₁ x + a • Hess s.u₂ x) := by
    have c : ContDiff ℝ 2 (a • s.u₂) := (hs.u₂.of_le (by decide)).const_smul a
    have c' : ContDiff ℝ 2 (a • s.u a) := hs.cu.const_smul a
    rw [hessian_eq hs.cphase.contDiffAt, phase, Hess_sub c' (cd_U _),
      Hess_U, sub_zero, Hess_smul, u, Hess_add (hs.u₁.of_le (by decide)) c, Hess_smul]
  suffices s.g a x * B (s.g a) (s.k a) x = s.g a x * (a • (s.B₁ x + a • s.B₂ a x)) by
    have f := congrArg ((s.g a x)⁻¹ * ·) this
    simpa only [← mul_assoc, nonsing_inv_mul _ hg.isUnit_det, one_mul] using f
  rw [lower_B hg (dk hk) hs.cphase.contDiffAt (hs.grad_eq hg), hess]
  change _ + W _ _ = _
  rw [hs.warp_eq, Matrix.mul_smul, mul_add, Matrix.mul_smul, B₂,
    ← mul_assoc, mul_nonsing_inv _ hg.isUnit_det, one_mul, g, add_mul, Matrix.smul_mul,
    B₁, ← mul_assoc η, eta_mul_eta, one_mul]
  simp only [smul_add, smul_sub]
  abel

lemma accel_eq : B (s.g a) (s.k a) x *ᵥ s.k a x = a^2 • s.acc a x := by
  rw [accel hg (dk hk) hs.cphase.contDiffAt (hs.grad_eq hg)
        (eik := a^2 • s.err a) ?_,
      grad_smul, smul_comm, mulVec_smul]
  · rfl
  · exact (hg.eventually (by decide)).mono fun _ hy => (hs.energy_eq hy).symm

lemma θ_accel :
    θ (s.g a) (fun y => B (s.g a) (s.k a) y *ᵥ s.k a y) x = a^2 * θ (s.g a) (s.acc a) x := by
  rw [← θ_smul]
  apply θ_congr
  filter_upwards [hg.eventually (by decide), hk.eventually (by decide)] with y gy ky
  exact hs.accel_eq gy ky

lemma dθ (hd : DifferentiableAt ℝ (s.θ₂ a) x) :
    fderiv ℝ (θ (s.g a) (s.k a)) x =
      a • (fderiv ℝ s.θ₁ x + a • fderiv ℝ (s.θ₂ a) x) := by
  have h : θ (s.g a) (s.k a) =ᶠ[𝓝 x] a • (s.θ₁ + a • s.θ₂ a) := by
    filter_upwards [hg.eventually (by decide), hk.eventually (by decide)] with y gy ky
    rw [θ, hs.B_eq gy ky, trace_smul, trace_add, trace_smul]
    rfl
  rw [h.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply, fderiv_add (hs.dθ₁ x) (hd.const_smul a),
    fderiv_const_smul_field, Pi.smul_apply]

end Valid

/-- Everything in the off-shell identity except the first-order
term, scaled to extract the second coefficient. -/
def obstruction (x : Vec) (a : ℝ) :=
  let m := s.B₁ x + a • s.B₂ a x
  fderiv ℝ (s.θ₂ a) x (s.k a x) +
    bil ((a^2)⁻¹ • ricci (s.g a) x) (s.k a x) (s.k a x) +
    trace (m * m) - θ (s.g a) (s.acc a) x

namespace Valid
variable {s} (hs : s.Valid) (x : Vec)
include hs

lemma eq : ∀ᶠ a in lim0, fderiv ℝ s.θ₁ x (s.k a x) = -a * s.obstruction x a := by
  have td := ((hs.tg x).tendsto_apply tendsto_const_nhds).matrix_det
  filter_upwards [self_mem_nhdsWithin, td.eventually_ne (det x),
      tc_cd (hs.tg x) (by decide), tc_cd (hs.tk x) (by decide),
      tc_cd (hs.t_θ₂ x) (by decide)] with a ha det' cg hk ct
  have hg : IsMetricAt 2 (s.g a) x := ⟨cg, .of_forall (hs.symm a), det'⟩
  have e := div_accel hg hk
  rw [hs.θ_accel hg hk, hs.B_eq hg hk, hs.dθ hg hk (ct.differentiableAt one_ne_zero),
    _root_.smul_apply, _root_.add_apply, _root_.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, trace_smul] at e
  simp only [smul_eq_mul] at e
  simp only [obstruction, bil, smul_mulVec, dotProduct_smul, smul_eq_mul]
  unfold bil at e
  change a ≠ 0 at ha
  field_simp
  linear_combination -e

lemma k_tendsto : Tendsto (fun a => s.k a x) lim0 (𝓝 s.l) := by
  simpa only [k_zero] using (hs.tk x).tendsto_apply tendsto_const_nhds

lemma θ_acc_tendsto : Tendsto (fun a => θ (s.g a) (s.acc a) x) lim0 (𝓝 0) := by
  have c := ((hs.tg x).christ (k := 1) (by decide) (det x)).tendsto_apply tendsto_const_nhds
  have g (j) : Tendsto (fun a => Γ (s.g a) j x) lim0 (𝓝 (Γ (s.g 0) j x)) :=
    tendsto_matrix.mpr fun i l => tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp c i) j) l
  have ha := (hs.t_acc x).tendsto_apply tendsto_const_nhds
  simp only [acc_zero, Pi.zero_apply] at ha
  rw [← trace_zero (n := Fin 4)]
  apply Filter.Tendsto.matrix_trace
  refine tendsto_matrix.mpr fun i j => ?_
  have da := (((hs.t_acc x).fderiv_right (m := 0) (by decide)).clm_apply
    (tendsCAt_fixed (c := e j))).tendsto_apply tendsto_const_nhds
  simp only [acc_zero, Pi.zero_apply, fderiv_zero] at da
  have h := da.add ((g j).matrix_mulVec ha)
  simp only [mulVec_zero, _root_.zero_apply, add_zero] at h
  exact tendsto_pi_nhds.mp h i

lemma obstruction_tendsto : Tendsto (s.obstruction x) lim0
    (𝓝 (fderiv ℝ (s.θ₂ 0) x s.l + trace (s.B₁ x * s.B₁ x))) := by
  have d := (((hs.t_θ₂ x).fderiv_right (m := 0) (by decide)).clm_apply
    ((hs.tk x).of_le (by decide))).tendsto_apply tendsto_const_nhds
  rw [k_zero] at d
  have r := (hs.vac x).tendsto_inv_smul_nhds_zero.mono_left (y := lim0) nhdsWithin_le_nhds
  have tv := hs.k_tendsto x
  have t := (slot.smul ((hs.t_B₂ x).tendsto_apply tendsto_const_nhds)).const_add (s.B₁ x)
  have h := ((d.add (tv.dotProduct (r.matrix_mulVec tv))).add
    (t.mul t).matrix_trace).sub (hs.θ_acc_tendsto x)
  simp only [zero_mulVec, dotProduct_zero, zero_smul, add_zero, sub_zero] at h
  exact h

lemma first_transport : fderiv ℝ s.θ₁ x s.l = 0 := by
  have h := slot.neg.mul (hs.obstruction_tendsto x)
  rw [neg_zero, zero_mul] at h
  exact tendsto_nhds_unique
    (((fderiv ℝ s.θ₁ x).continuous.tendsto _).comp (hs.k_tendsto x))
    (h.congr' ((hs.eq x).mono fun _ e => e.symm))

lemma second_transport (hz : s.θ₁ = 0) :
    fderiv ℝ (s.θ₂ 0) x s.l = -trace (s.B₁ x * s.B₁ x) := by
  rw [← add_eq_zero_iff_eq_neg]
  refine tendsto_nhds_unique (hs.obstruction_tendsto x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hs.eq x, self_mem_nhdsWithin] with a e ha
  rw [hz, fderiv_zero, Pi.zero_apply, _root_.zero_apply] at e
  exact ((mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr ha)).symm

end Valid

/-! ### Boundary terms for the two halves -/

end Line

def Fades {E : Type} [NormedAddCommGroup E] (h : Half) (r : ℝ) (f : Vec → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec, 0 ≤ h.sign * x 0 → ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-r)

def horizon : Half → Filter ℝ
| .past => atBot
| .future => atTop

instance (h : Half) : (horizon h).NeBot := by cases h <;> unfold horizon <;> infer_instance

namespace Fades
variable {E : Type} [NormedAddCommGroup E] {h : Half} {f : Vec → E}

lemma go (hf : Fades h 0.7 f) {X : Type} {l : Filter X} {v : X → Vec}
    (hv : Tendsto (fun t => ‖v t‖) l atTop)
    (hs : ∀ᶠ t in l, 0 ≤ h.sign * v t 0) :
    Tendsto (fun t => f (v t)) l (𝓝 0) := by
  obtain ⟨C, -, he⟩ := hf
  refine squeeze_zero_norm' (hs.mono fun t => he (v t)) ?_
  have hv' : Tendsto (fun t => 1 + ‖v t‖) l atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hv
  simpa only [mul_zero] using!
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.7)).comp hv').const_mul C

lemma seam (hf : Fades h 0.7 f) :
    Tendsto (fun x => f (tx 0 x)) (cocompact (V 3)) (𝓝 0) :=
  hf.go (tendsto_atTop_mono (fun x => by rw [norm_tx]; exact le_max_right ..)
    tendsto_norm_cocompact_atTop) (.of_forall (by simp))

lemma passage (x : Vec) (n : V 3) (t : ℝ) : ‖x 0 + t‖ ≤ ‖x + t • L n‖ := by
  simpa [L] using norm_le_pi_norm (x + t • L n) 0

lemma ray (hf : Fades h 0.7 f) (x : Vec) (n : V 3) :
    Tendsto (fun t : ℝ => f (x + t • L n)) (horizon h) (𝓝 0) := by
  cases h
  · have vt := tendsto_atBot_add_const_left _ (x 0) tendsto_id
    exact hf.go (tendsto_atTop_mono (passage x n) (tendsto_abs_atBot_atTop.comp vt))
      ((vt.eventually (eventually_le_atBot 0)).mono fun _ hv => by
        simpa [Half.sign, L, ← neg_add_rev] using hv)
  · have vt := tendsto_atTop_add_const_left _ (x 0) tendsto_id
    exact hf.go (tendsto_atTop_mono (passage x n) (tendsto_abs_atTop_atTop.comp vt))
      ((vt.eventually (eventually_ge_atTop 0)).mono fun _ hv => by
        simpa [Half.sign, L, ← neg_add_rev] using hv)

open MeasureTheory

lemma integrable (hp : Fades .past 1.4 f) (hf : Fades .future 1.4 f)
    (hc : Continuous f) (x : Vec) (n : V 3) :
    Integrable (fun t : ℝ => f (x + t • L n)) := by
  obtain ⟨A, hA, ha⟩ := hp
  obtain ⟨B, _, hb⟩ := hf
  have h (y) : ‖f y‖ ≤ max A B * (1 + ‖y‖) ^ (-1.4 : ℝ) := by
    rcases le_total (y 0) 0 with hy | hy
    · exact (ha y (by simpa [Half.sign])).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact (hb y (by simpa [Half.sign])).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have hint : Integrable (fun t : ℝ => (1 + ‖x 0 + t‖) ^ (-1.4 : ℝ)) :=
    (integrable_one_add_norm (by norm_num)).comp_add_left _
  refine (hint.const_mul (max A B)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => (h _).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact passage ..) (by norm_num))
    (hA.trans (le_max_left ..))

end Fades

open MeasureTheory

lemma ray_deriv {f : Scalar} (df : ∀ x, DifferentiableAt ℝ f x)
    (v x : Vec) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + t • v) v) t := by
  refine (df _).hasFDerivAt.comp_hasDerivAt t ?_
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

lemma invariant {f : Scalar} (df : ∀ x, DifferentiableAt ℝ f x) {v : Vec}
    (hf : ∀ x, fderiv ℝ f x v = 0) (x : Vec) (t : ℝ) :
    f (x + t • v) = f x := by
  have g (t : ℝ) := ray_deriv df v x t
  simpa using is_const_of_deriv_eq_zero (fun t => (g t).differentiableAt)
    (fun t => (g t).deriv.trans (hf _)) t 0

namespace Line
variable (s : Line)

def source (x : Vec) := trace (s.B₁ x * s.B₁ x)

structure End (h : Half) : Prop extends s.Valid where
  origin₁ : s.u₁ 0 = 0
  origin₂ : s.u₂ 0 = 0
  decay₁ : Fades h 0.7 (fderiv ℝ s.u₁)
  decay₂ : Fades h 0.7 (fderiv ℝ s.u₂)
  trace₁ : Fades h 0.7 s.θ₁
  trace₂ : Fades h 0.7 (s.θ₂ 0)
  source : Fades h 1.4 s.source

lemma End.trace_zero {s : Line} {h} (hs : s.End h) : s.θ₁ = 0 := by
  funext x
  have ht := hs.trace₁.ray x s.n
  simp_rw [invariant hs.toValid.dθ₁ hs.toValid.first_transport] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

lemma End.primitive {s : Line} {h} (hs : s.End h) (x : Vec) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -s.θ₂ 0 (x + t • s.l)) (s.source (x + t • s.l)) t := by
  have h := (ray_deriv hs.toValid.dθ₂ s.l x t).neg
  rw [hs.toValid.second_transport _ hs.trace_zero, neg_neg] at h
  exact h

/-- The two ends for the same metric data. We identify the first-order
metric coefficient as the free pulse, in order to read the jump via the
potential. -/
structure Pair (r : Line) (P : Profile) : Prop where
  past : s.End .past
  future : r.End .future
  same_n : s.n = r.n
  same_h₁ : s.h₁ = r.h₁
  same_h₂ : s.h₂ = r.h₂
  wave : r.h₁ = mat ∘ P.wave
  diff : Differentiable ℝ P.wave
  good : P.Good

/-- Normalizations and decay used at both orders of the Poisson comparison. -/
structure Fixed (n : V 3) (u : Scalar) : Prop where
  cd : ContDiff ℝ 2 u
  origin : u 0 = 0
  invariant (x : Vec) (t : ℝ) : u (x + t • L n) = u x
  decay : Tendsto (fun x => fderiv ℝ u (tx 0 x)) (cocompact (V 3)) (𝓝 0)

lemma fixed {u v : Scalar} {n : V 3}
    (du : ContDiff ℝ 3 u) (dv : ContDiff ℝ 3 v)
    (u₀ : u 0 = 0) (v₀ : v 0 = 0)
    (hu : Fades .past 0.7 (fderiv ℝ u)) (hv : Fades .future 0.7 (fderiv ℝ v))
    (tr : ∀ x, fderiv ℝ u x (L n) = fderiv ℝ v x (L n)) :
    Fixed n (u - v) := by
  have a := du.differentiable (by decide)
  have b := dv.differentiable (by decide)
  have e (x) := fderiv_sub (a x) (b x)
  refine ⟨(du.sub dv).of_le (by decide), by simp [u₀, v₀], ?_, ?_⟩
  · exact invariant (a.sub b)
      (fun x => by rw [e, _root_.sub_apply, tr, sub_self])
  · simp_rw [e]
    simpa only [sub_self] using hu.seam.sub hv.seam

lemma Fixed.harmonic [PotentialTheory] {P : Profile} {n : V 3} {u : Scalar}
    (h : Fixed n u) (hP : P.Good) (hn : rad n = 1)
    (hz : ∀ x, trace (η * Hess u x) = 0) : u = 0 := by
  have hp := hP.potential_phi hn
  let w := phi P n
  suffices Potential P n (u + w) from add_right_cancel
    ((hP.eq_phi hn this).trans (zero_add w).symm)
  have d : ContDiff ℝ 2 (u + w) := h.cd.add hp.cd
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · simp [w, h.origin, hp.origin]
  · simp [w, h.invariant, hp.invariant]
  · unfold w
    simp_rw [fderiv_add (h.cd.differentiable (by decide) _) (hp.cd.differentiable (by decide) _)]
    simpa only [add_zero] using h.decay.add hp.decay
  · obtain ⟨ψ, hψ, eq⟩ := hp.poisson
    refine ⟨ψ, hψ, fun x => ?_⟩
    rw [hessian_eq d.contDiffAt]
    unfold w
    rw [← eq, hessian_eq hp.cd.contDiffAt, Hess_add h.cd hp.cd,
      mul_add, trace_add, hz, zero_add]

namespace Pair
variable {s r : Line} {P : Profile} (h : s.Pair r P)
include h

lemma hl : s.l = r.l := congrArg L h.same_n

lemma same [PotentialTheory] : s.u₁ = r.u₁ := by
  have f : Fixed r.n (s.u₁ - r.u₁) :=
    fixed h.past.u₁ h.future.u₁ h.past.origin₁ h.future.origin₁ h.past.decay₁ h.future.decay₁
      (fun x => by
        change _ = fderiv ℝ _ _ r.l
        rw [h.future.first, ← h.same_n, h.past.first, h.same_h₁, h.hl])
  apply sub_eq_zero.mp
  refine f.harmonic h.good h.future.unit (fun x => ?_)
  have e : trace (s.B₁ x - r.B₁ x) = 0 := by
    rw [trace_sub]
    change s.θ₁ x - r.θ₁ x = 0
    rw [h.past.trace_zero, h.future.trace_zero, sub_self]
  rw [B₁, B₁, h.same_h₁, h.hl, ← mul_sub, add_sub_add_right_eq_sub] at e
  rwa [Hess_sub (h.past.u₁.of_le (by decide)) (h.future.u₁.of_le (by decide))]

lemma linear : LinearPhase P r.n r.u₁ where
  cd := h.future.u₁.of_le (by decide)
  origin := h.future.origin₁
  transport x := by rw [h.future.first, h.wave]; rfl
  decay x := h.future.decay₁.ray x r.n

lemma energy (x : Vec) : Profile.energy P r.n r.u₁ x = r.source x := by
  have e : η * shear P r.n r.u₁ x = r.B₁ x := by
    rw [B₁, h.wave, fderiv_comp _ mat.differentiableAt (h.diff x), mat.fderiv]
    apply congrArg (η * ·)
    unfold shear
    rw [hessian_eq h.linear.cd.contDiffAt]
    rfl
  simp only [Profile.energy, e, source]

variable [PotentialTheory]

lemma p_same (x : Vec) : s.p 0 x = r.p 0 x := by
  simp only [Line.p, u_zero, h_zero, h.same, h.same_h₁, h.hl]

lemma v_same (x : Vec) : s.v 0 x = r.v 0 x := by simp only [v, g_zero, h.p_same]

lemma B_same (x : Vec) : s.B₁ x = r.B₁ x := by
  simp only [B₁, h.same_h₁, h.same, h.hl]

lemma source_same : s.source = r.source := by
  funext x; simp only [source, h.B_same]

open _root_.Set

lemma ray_integral (x : Vec) :
    (∫ t : ℝ, r.source (x + t • r.l)) = -s.θ₂ 0 x + r.θ₂ 0 x := by
  have cb : Continuous r.B₁ := continuous_iff_continuousAt.mpr fun y =>
    (h.future.toValid.t_B₁ y).contDiffAt.continuousAt
  have hp := h.past.source
  rw [h.source_same] at hp
  have hi := hp.integrable h.future.source ((cb.mul cb).matrix_trace) x r.n
  change Integrable (fun t : ℝ => r.source (x + t • r.l)) at hi
  rw [← integral_add_compl measurableSet_Iic hi (s := Iic 0), compl_Iic]
  have d := h.past.primitive x
  rw [h.hl, h.source_same] at d
  have p := (h.past.trace₂.ray x r.n).neg
  have f := (h.future.trace₂.ray x r.n).neg
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => d t) hi.integrableOn p,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => h.future.primitive x t) hi.integrableOn f]
  simp

theorem jump : s.u₂ - r.u₂ = phi P r.n := by
  have f : Fixed r.n (s.u₂ - r.u₂) :=
    fixed h.past.u₂ h.future.u₂ h.past.origin₂ h.future.origin₂ h.past.decay₂ h.future.decay₂
      (fun x => by
        change _ = fderiv ℝ _ _ r.l
        rw [h.future.second, ← h.same_n, h.past.second, h.same_h₂, h.hl, h.p_same, h.v_same])
  apply h.good.eq_phi h.future.unit
  refine ⟨f.cd, f.origin, f.invariant, f.decay, r.u₁, h.linear, fun x => ?_⟩
  have sub : s.θ₂ 0 x - r.θ₂ 0 x = trace (η * hessian (s.u₂ - r.u₂) x) := by
    rw [θ₂, θ₂, ← trace_sub, hessian_eq f.cd.contDiffAt,
      Hess_sub (h.past.u₂.of_le (by decide)) (h.future.u₂.of_le (by decide))]
    simp only [B₂, g_zero, h_zero, inv_eta, h.same_h₁, h.same_h₂, h.v_same, h.B_same, h.hl]
    rw [← mul_sub, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  simp_rw [h.energy]
  rw [h.ray_integral, ← sub, neg_sub]
  abel

end Pair
end Line
end Ray

/-! ## Applying the jump to the sweep and finishing the phase theorem -/

open Coord Profile EAlg Filter Ray Ultra Zoom
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff Topology

open scoped FastInstances.Normed
sb_fix_matrix

def Data.line (D : Data) (h : Half) (p : Par) : Line :=
  ⟨p.2, mat ∘ D.k₁, mat ∘ D.k₂, D.u₁ h p, D.u₂ h p⟩

lemma Data.line_valid {D : Data} {h : Half} {p : Par} {P : Profile}
    (he : D.k₁ = P.wave) (hv : Vacuum P D.k₂)
    (h₁ : ContDiff ℝ 2 D.k₁) (h₂ : ContDiff ℝ 2 D.k₂)
    (u₁ : ContDiff ℝ 3 (D.u₁ h p)) (u₂ : ContDiff ℝ 3 (D.u₂ h p))
    (sol : ∀ x, D.Solving h p x) :
    (D.line h p).Valid := by
  let s := D.line h p
  have g (a : ℝ) : s.g a = metric (quad P D.k₂ a) := by
    funext x
    rw [metric_eq, Line.g, Line.h, quad, ← he]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, sq, mul_smul, smul_add]
    rfl
  change s.Valid
  refine ⟨(sol 0).direction, mat.contDiff.comp h₁, mat.contDiff.comp h₂, u₁, u₂, ?_, ?_, ?_, ?_⟩
  · simp_rw [g]
    exact fun _ _ => metric_sym ..
  · simp_rw [g]
    exact hv
  · intro x
    change fderiv ℝ (D.u₁ h p) x (L p.2) = LL p.2 D.k₁ x / 2
    rw [(sol x).tr₁, f₁, smul_eq_mul]; ring
  · intro x
    rw [Line.v, Line.p, Line.g_zero, inv_eta, Line.u_zero, Line.h_zero]
    change fderiv ℝ (D.u₂ h p) x (L p.2) =
      (LL p.2 D.k₂ x - D.P₁ h p x ⬝ᵥ D.V₁ h p x) / 2
    rw [(sol x).tr₂, f₂, smul_eq_mul]; ring

section
open scoped Ultra.Grow
variable [Zoom]

abbrev Decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (Vec → E)) (x : Hy Vec) := AllJetAt (slack x) (M x)⁻¹ f x

structure Faint (s : Hy Line) (x : Hy Vec) : Prop where
  speed : ‖s.l‖ ≲[slack x] 1
  h₁ : Decay s.h₁ x
  h₂ : Decay s.h₂ x
  d₁ : Decay (fderiv ℝ s.u₁) x
  d₂ : Decay (fderiv ℝ s.u₂) x

namespace Faint
variable {s : Hy Line} {x : Hy Vec}

lemma B₁ (hs : Faint s x) : Decay s.B₁ x :=
  ((hs.d₁.map row).fderiv.map J |>.add
    ((hs.h₁.fderiv.bilinear W (.const hs.speed)).mono (by ugrow []))).map
      (matrixMulB (eta 4))

lemma p (hs : Faint s x) : Decay (fun x => s.p 0 x) x := by
  simp only [Line.p, Line.u_zero, Line.h_zero]
  exact (hs.d₁.map row).sub
    ((hs.h₁.bilinear mulVecB (.const hs.speed)).mono (by ugrow []))

lemma v (hs : Faint s x) : Decay (fun x => s.v 0 x) x := by
  simp only [Line.v, Line.g_zero, inv_eta]
  exact hs.p.map (mulVecB (eta 4))

lemma B₂ (hs : Faint s x) : Decay (fun x => s.B₂ 0 x) x := by
  simp only [Line.B₂, Line.g_zero, Line.h_zero, inv_eta]
  have m : (M x)⁻¹ * (M x)⁻¹ ≲[slack x] (M x)⁻¹ := by ugrow [M_tick x]
  exact (((((hs.d₂.map row).fderiv.map J).add
    ((hs.h₂.fderiv.bilinear W (.const hs.speed)).mono (by ugrow []))).add
      ((hs.h₁.fderiv.bilinear W hs.v).mono m)).sub
        ((hs.h₁.bilinear matrixMulB hs.B₁).mono m)).map (matrixMulB (eta 4))

variable [Early] {h : Hy Half}

lemma fades {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Vec → E)}
    (hf : ∀ x : Hy Vec, Ev (0 ≤ Half.sign h * x 0) → Decay f x) :
    Ev (Fades h 0.7 f) := by
  have he : Ev (∀ x : Vec, 0 ≤ Half.sign h * x 0 →
      ‖f x‖ ≤ b⁻¹ * (1 + ‖x‖) ^ (-0.7 : ℝ)) := by
    rw [ev_forall]
    intro x; rw [ev_imp]
    intro hx
    ugrow [slack_coarse (hf x hx).val, b_tick, M_tick x]
  filter_upwards [b_tick.1, he] with i hb he using ⟨_, inv_nonneg.mpr hb.le, he⟩

lemma source (hf : ∀ x : Hy Vec, Ev (0 ≤ Half.sign h * x 0) → Faint s x) :
    Ev (Fades h 1.4 s.source) := by
  have he : Ev (∀ x : Vec, 0 ≤ Half.sign h * x 0 →
      ‖s.source x‖ ≤ b⁻¹ * (1 + ‖x‖) ^ (-1.4 : ℝ)) := by
    rw [ev_forall]
    intro x; rw [ev_imp]
    intro hx
    have g := (hf x hx).B₁
    have e : AllJetAt (slack x) ((M x)⁻¹ * (M x)⁻¹) s.source x :=
      (g.bilinear matrixMulB g).map tr
    ugrow [slack_coarse e.val, b_tick, M_tick x]
  filter_upwards [b_tick.1, he] with i hb he using ⟨_, inv_nonneg.mpr hb.le, he⟩

lemma boundary (hf : ∀ x : Hy Vec, Ev (0 ≤ Half.sign h * x 0) → Faint s x)
    (he : Ev (s.Valid ∧ s.u₁ 0 = 0 ∧ s.u₂ 0 = 0)) :
    Ev (s.End h) := by
  have t₁ : Ev (Fades h 0.7 s.θ₁) := fades fun x hx => (hf x hx).B₁.map tr
  have t₂ : Ev (Fades h 0.7 (s.θ₂ 0)) := fades fun x hx => (hf x hx).B₂.map tr
  have d₁ := fades fun x hx => (hf x hx).d₁
  have d₂ := fades fun x hx => (hf x hx).d₂
  filter_upwards [he, d₁, d₂, t₁, t₂, source hf] with i hv d₁ d₂ t₁ t₂ h
  exact ⟨hv.1, hv.2.1, hv.2.2, d₁, d₂, t₁, t₂, h⟩

end Faint

variable [Early] {P : Hy Profile} {D : Hy Data} {p : Hy Par}

omit [Early] in
lemma Radiating.cd {k : Hy Tensor} (hk : Radiating k) (n : ℕ) :
    Ev (ContDiff ℝ n k) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun x => (hk.size x n).cd

lemma Ready.boundary (hd : Ready D) (hp : Ev (p ∈ domain b))
    (he : Ev (D.k₁ = P.wave)) (hv : Ev (Vacuum P D.k₂)) (h : Hy Half) :
    Ev ((D.line h p).End h) := by
  have u := hd.echo₁ h
  have v := hd.echo₂ h
  apply Faint.boundary
  · intro x hx
    have hc : Clear h x := by
      have hb : Ev (0 < b ∧ b ≤ 1) := by ugrow [b_tick]
      exact ⟨1, (hb.and hx).mono (fun z => Lit.of_time z.1 z.2), by ugrow []⟩
    have speed : ‖L p.2‖ ≲[slack x] 1 := by ugrow [L_bd hp]
    exact ⟨speed, (hd.one.size x).map mat, (hd.two.size x).map mat,
      u.decay hp hc, v.decay hp hc⟩
  · filter_upwards [hp, he, hv, hd.one.cd 2, hd.two.cd 2, u.reg.cd 3 hp, v.reg.cd 3 hp,
        hd.solves h, u.zero, v.zero] with i hp he hv h₁ h₂ u v sol z z'
    exact ⟨Data.line_valid he hv h₁ h₂ u v (sol _ hp), z _ hp, z' _ hp⟩

variable [PotentialTheory]

lemma Ready.link (hd : Ready D) (he : Ev (D.k₁ = P.wave)) (hb : Base P D.k₂) :
    Link D P := by
  rw [Link, ev_forall]
  intro p
  rw [ev_imp]
  intro hp
  filter_upwards [hd.boundary hp he hb.vacuum Half.past, hd.boundary hp he hb.vacuum Half.future,
      he, hb.good, hb.first.cd 1] with i h h' he g cd
  have a : (D.line .past p).Pair (D.line .future p) P :=
    ⟨h, h', rfl, rfl, rfl, by rw [← he]; rfl, cd.differentiable (by decide), g⟩
  exact ⟨a.same, a.jump⟩

end

lemma Data.k_formula (P : Profile) (k₂ : Tensor) (k₃ : ℝ → Tensor) (a : ℝ) :
    Data.k ⟨P.wave, k₂, k₃⟩ a = quad P k₂ a + a^3 • k₃ a := by
  simp only [Data.k, Data.k', Data.k₂', quad, pow_succ, pow_zero, one_mul, smul_add, mul_smul, add_assoc]

lemma Radiating.zero [Zoom] : Radiating (fun _ => 0) where
  size _ := .zero
  null _ z := by
    unfold LL
    simp only [map_zero, bil, Matrix.zero_mulVec, dotProduct_zero, fderiv_fun_const]
    exact .zero

/-- Mp1, construction of phases, given the Poisson theory of the impulse. -/
public theorem theory [PotentialTheory] : Theory where
  weak := by
    intro _ _ _ _
    refine ⟨fun P k₂ => out (Data.basePair ⟨P.wave, k₂, 0⟩), ?_⟩
    intro P k₂ a hb ha
    let D : Hy Data := ⟨P.wave, k₂, 0⟩
    have hd : Ready D := ⟨hb.first, hb.second, RadField.const Radiating.zero⟩
    refine weak_phase hd (hd.link (.of_forall rfl) hb) ha (.of_forall ?_)
    unfold D
    intro
    rw [Data.k_formula, Pi.zero_apply, smul_zero, add_zero]
  strong := by
    intro _ _ P k hi
    obtain ⟨k₂, k₃, hb, he, hr, ht⟩ := hi
    let D : Hy Data := ⟨P.wave, k₂, k₃⟩
    have hd : Ready D := by
      refine ⟨hb.first, hb.second, ?_, fun hp => hr _ hp.left⟩
      intro j
      filter_upwards [ht j] with i ht p hp z
      exact (ht _ hp.1 z).reindex (continuous_fst.continuousWithinAt.tendsto_nhdsWithin
        (fun _ hx => hx.1))
    refine strong_phase hd (hd.link (.of_forall rfl) hb) ?_
    unfold D
    simp only [Data.k_formula]
    exact he

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Phase.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase
