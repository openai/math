module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.SystemDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Far system: conformal double-null geometry

Local identities in the far strip (see CLK W.2 and V Q.2). We
use the Einstein-scale
identities with scale `yLoc = exp(t) Y`; its gradient is `exp(t) N`
where `N = (∂t − Y ∂Y + b)/f`.

* Frame-independent calculations: `Interior`. Hessian/Lie identities,
  Schouten evolution, trace evolution. Proves `TransportAPI`.
* Moving frame: `Physical`. Cartan curvature identity, null structure
  equations, transport of the frame.
* A boundary vanishing calculation.

Here `Idx` indexes null frame vectors (including screen vectors);
`E` records angular components, `H` is its inverse.
The connection coefficients are `Γ i j k = <∇_{e i} e j, e k>`.
Frame components of the Schouten tensor are `S i j`.
All are fields in our local coordinates for fixed raw data `X`
(unphysical metric, frame); `diff` differentiates such a field in
a frame direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith TensorRing.Gen
open Coord _root_.Filter _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev I := Fin 4
abbrev A := Fin 2
abbrev M := Mat 4 4
abbrev VF := V 4 → V 4

variable {K : V 4 → M} {z : V 4}

section Derivative
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : V 4 → F} {r : V 4 → ℝ}

/-- Coordinate derivative in a direction. -/
def D (u : V 4 → F) (z v : V 4) : F := fderiv ℝ u z v

lemma D_sum (u : V 4 → F) (z v : V 4) :
    D u z v = ∑ i, v i • pd i u z :=
  fderiv_apply_eq_sum_pd ..

lemma D_const (c : F) (z v : V 4) : D (fun _ ↦ c) z v = 0 := by simp [D]

lemma D_congr {u' : V 4 → F} (h : u =ᶠ[𝓝 z] u') (v : V 4) :
    D u z v = D u' z v := by rw [D, D, h.fderiv_eq]

lemma D_zero (h : ∀ᶠ x in 𝓝 z, u x = 0) (v : V 4) : D u z v = 0 :=
  (D_congr (u' := fun _ ↦ 0) h v).trans (D_const ..)

lemma D_smul (hr : DifferentiableAt ℝ r z) (hu : DifferentiableAt ℝ u z) (v : V 4) :
    D (fun x ↦ r x • u x) z v = D r z v • u z + r z • D u z v := by
  unfold D; rw [fderiv_fun_smul hr hu, add_comm]
  rfl

lemma D_mul {s : V 4 → ℝ} (hr : DifferentiableAt ℝ r z) (hs : DifferentiableAt ℝ s z)
    (v : V 4) : D (fun x ↦ r x * s x) z v = D r z v * s z + r z * D s z v :=
  D_smul hr hs v

lemma D_proj (i : I) (z v : V 4) : D (fun x ↦ x i) z v = v i := by
  rw [D, (hasFDerivAt_apply _ _).fderiv]; rfl

lemma D_exp (hr : DifferentiableAt ℝ r z) (v : V 4) :
    D (fun x ↦ Real.exp (r x)) z v = Real.exp (r z) * D r z v := by
  rw [D, hr.hasFDerivAt.exp.fderiv]; rfl

lemma D_app {ι : Type} [Fintype ι] {p : V 4 → ι → ℝ}
    (hp : DifferentiableAt ℝ p z) (i : ι) (v : V 4) :
    D (fun x ↦ p x i) z v = D p z v i := by
  simp only [D_sum, pd_apply hp, Finset.sum_apply, Pi.smul_apply]

lemma D_entry {n : ℕ} {m : V 4 → Mat n n} (hm : DifferentiableAt ℝ m z)
    (i j : Fin n) (v : V 4) : D (fun x ↦ m x i j) z v = D m z v i j := by
  simp only [D_sum, pd_matrix_elem hm, Matrix.sum_apply, Matrix.smul_apply]

lemma D_bil (hk : DifferentiableAt ℝ K z) {a b : VF} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (v : V 4) :
    D (fun x ↦ bil (K x) (a x) (b x)) z v =
      bil (D K z v) (a z) (b z) + bil (K z) (D a z v) (b z) + bil (K z) (a z) (D b z v) := by
  simp only [bil, D_sum, pd_dotProduct ha (hk.matrix_mulVec hb), pd_matrix_mulVec hk hb]
  simp only [mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply]
  tensor_ring!

end Derivative

def cov (K : V 4 → M) (a : VF) (z v : V 4) : V 4 :=
  D a z v + christApply K z v (a z)

lemma D_bil_cov (K : V 4 → M) {m : V 4 → M} (hm : DifferentiableAt ℝ m z)
    {a b : VF} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : V 4) :
    D (fun x ↦ bil (m x) (a x) (b x)) z v =
      (∑ k, ∑ i, ∑ j, nabla K m z k i j * v k * a z i * b z j) +
      bil (m z) (cov K a z v) (b z) + bil (m z) (a z) (cov K b z v) := by
  rw [D_bil hm ha hb, D_sum m]
  simp only [bil, dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply,
    nabla, cov, Pi.add_apply, christApply]
  tensor_ring!

section Connection
variable [CurvatureAPI] (h : IsMetricAt 1 K z)
include h

lemma D_metric {a b : VF} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (v : V 4) :
    D (fun x ↦ bil (K x) (a x) (b x)) z v =
      bil (K z) (cov K a z v) (b z) + bil (K z) (a z) (cov K b z v) := by
  rw [D_bil_cov K (h.contDiffAt.differentiableAt one_ne_zero) ha hb, h.nabla_metric]
  simp

omit [CurvatureAPI] in
lemma d_sym (v : V 4) : (D K z v).IsSymm :=
  fderiv_symm h.eventually_isSymm v

lemma christ_comm (u v : V 4) :
    christApply K z u v = christApply K z v u := by
  funext i
  unfold christApply
  tensor_ring! [h.christ_symm]

lemma metric_compat (u v w : V 4) :
    bil (D K z u) v w = bil (K z) (christApply K z u v) w +
      bil (K z) v (christApply K z u w) := by
  simp only [D_sum, bil, dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply,
    christApply, h.pd_metric]
  tensor_ring!
end Connection

lemma lower_christ (hs : (K z).IsSymm) (hd : (K z).det ≠ 0) (u v w : V 4) :
    bil (K z) (christApply K z u v) w =
      (bil (D K z u) v w + bil (D K z v) u w - bil (D K z w) u v) / 2 := by
  simp only [D_sum, bil, dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply,
    christApply, christ]
  tensor_ring! [hs.inv.apply, inv_mul_delta hd]

lemma cov_grad [CurvatureAPI] (h : IsMetricAt 1 K z) {u : V 4 → ℝ}
    (hu : ContDiffAt ℝ 2 u z) (v w : V 4) :
    bil (K z) (cov K (gradUp K u) z v) w = bil (hessian K u z) v w := by
  simp only [cov, D_sum, bil, dotProduct, mulVec, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, h.pd_gradUp hu, christApply]
  tensor_ring! [h.isSymm.inv.apply, inv_mul_delta h.det_ne]

lemma cov_smul (K : V 4 → M) {a : VF} {r : V 4 → ℝ} (ha : DifferentiableAt ℝ a z)
    (hr : DifferentiableAt ℝ r z) {b : VF} (hb : b =ᶠ[𝓝 z] fun x ↦ r x • a x) (v : V 4) :
    cov K b z v = D r z v • a z + r z • cov K a z v := by
  rw [cov, D_congr hb, hb.eq_of_nhds, D_smul hr ha, christApply_smul_right,
    cov, smul_add, add_assoc]

/-! ### Coordinate helpers -/

variable {r : ℕ∞ω}

lemma cd_proj (i : I) : ContDiffAt ℝ r (fun x ↦ x i) z :=
  (contDiff_apply ℝ ℝ i).contDiffAt
lemma diff_proj (i : I) : DifferentiableAt ℝ (fun x ↦ x i) z :=
  (hasFDerivAt_apply i z).differentiableAt

lemma bil_add {n : ℕ} (m m' : Mat n n) (v w : V n) :
    bil (m + m') v w = bil m v w + bil m' v w := by
  rw [bil, add_mulVec, dotProduct_add]; rfl

lemma bil_smul {n : ℕ} (r : ℝ) (m : Mat n n) (v w : V n) :
    bil (r • m) v w = r * bil m v w := by
  rw [bil, smul_mulVec, dotProduct_smul]; rfl

lemma bil_neg {n : ℕ} (m : Mat n n) (v w : V n) :
    bil (-m) v w = -bil m v w := by
  rw [bil, neg_mulVec, dotProduct_neg]; rfl

def L : V 4 := -Pi.single 0 1

lemma L0 : L 0 = -1 := by simp [L]
lemma L1 : L 1 = 0 := by simp [L]

lemma D_L {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : V 4 → F) (z : V 4) :
    D a z L = -pd 0 a z := by rw [D, L, map_neg]; rfl

def up (v : V 2) : V 4 := tx 0 (tx 0 v)
lemma up0 (v : V 2) : up v 0 = 0 := rfl
lemma up1 (v : V 2) : up v 1 = 0 := rfl

lemma up_single (i : Fin 2) : up (Pi.single i 1) = Pi.single i.succ.succ 1 := by
  rw [up, tx_single_succ, tx_single_succ]

lemma bil_up (m : M) (v w : V 2) : bil m (up v) (up w) = bil (σ m) v w := by
  simp [up, bil, dotProduct, mulVec, Fin.sum_univ_succ, σ]

def NF (Y : ℝ) (m : M) : V 4 := (f m)⁻¹ • nvec Y (bsh m)
def N (K : V 4 → M) (z : V 4) := NF (z 0) (K z)

lemma N0 : N K z 0 = (f (K z))⁻¹ * -z 0 := rfl
lemma N1 : N K z 1 = (f (K z))⁻¹ := mul_one _

def ex (z : V 4) := Real.exp (z 1)
lemma cd_ex : ContDiffAt ℝ r ex z := (cd_proj 1).exp
lemma diff_ex : DifferentiableAt ℝ ex z := (diff_proj 1).exp
lemma ex_ne (z : V 4) : ex z ≠ 0 := Real.exp_ne_zero _
lemma y_eq (z : V 4) : yLoc z = ex z * z 0 := rfl
lemma cd_y : ContDiffAt ℝ r yLoc z := cd_ex.mul (cd_proj 0)
lemma D_ex (z v : V 4) : D ex z v = ex z * v 1 := by
  unfold ex; rw [D_exp (diff_proj 1), D_proj]

section CD
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : F → M} {x : F}
lemma cd_f (h : ContDiffAt ℝ r m x) :
    ContDiffAt ℝ r (f ∘ m) x := h.matrix_elem _ _
lemma cd_σ (h : ContDiffAt ℝ r m x) :
    ContDiffAt ℝ r (σ ∘ m) x :=
  contDiffAt_matrix.mpr fun _ _ ↦ h.matrix_elem _ _

lemma cd_b (h : ContDiffAt ℝ r m x) (hd : (σ (m x)).det ≠ 0) :
    ContDiffAt ℝ r (bsh ∘ m) x :=
  (((cd_σ h).matrix_inv hd).matrix_mulVec (contDiffAt_pi.mpr fun _ ↦ h.matrix_elem _ _)).neg

lemma cd_N {Y : F → ℝ} (h : ContDiffAt ℝ r m x) (hy : ContDiffAt ℝ r Y x)
    (hd : (σ (m x)).det ≠ 0) (hp : f (m x) ≠ 0) :
    ContDiffAt ℝ r (fun x ↦ NF (Y x) (m x)) x :=
  ((cd_f h).inv hp).smul (hy.neg.tx (contDiffAt_const.tx (cd_b h hd)))

end CD

lemma D_σ (h : ContDiffAt ℝ 1 K z) (v : V 4) :
    D (σ ∘ K) z v = σ (D K z v) := by
  ext i j
  rw [← D_entry ((cd_σ h).differentiableAt one_ne_zero)]
  exact D_entry (h.differentiableAt one_ne_zero) i.succ.succ j.succ.succ v

lemma D_tx {n : ℕ} {t : V 4 → ℝ} {a : V 4 → V n}
    (ht : DifferentiableAt ℝ t z) (ha : DifferentiableAt ℝ a z) (v : V 4) :
    D (fun x ↦ tx (t x) (a x)) z v = tx (D t z v) (D a z v) := by
  ext i
  rw [← D_app (ht.tx ha)]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp [D_app ha]

lemma D_up {a : V 4 → V 2} (ha : DifferentiableAt ℝ a z) (v : V 4) :
    D (fun x ↦ up (a x)) z v = up (D a z v) := by
  have h : DifferentiableAt ℝ (fun _ : V 4 ↦ (0 : ℝ)) z := differentiableAt_const _
  unfold up; rw [D_tx h (h.tx ha), D_tx h ha, D_const]

def T (K : V 4 → M) (z : V 4) := nvec (z 0) (bsh (K z))

lemma D_T (ha : DifferentiableAt ℝ (bsh ∘ K) z) (v : V 4) :
    D (T K) z v = v 0 • L + up (D (bsh ∘ K) z v) := by
  have h : DifferentiableAt ℝ (fun _ : V 4 ↦ (1 : ℝ)) z := differentiableAt_const _
  change D (fun x ↦ tx (-x 0) (tx 1 ((bsh ∘ K) x))) _ _ = _
  have dn : D (fun x ↦ -x 0) z v = -v 0 := by
    simpa [D] using congrArg Neg.neg (D_proj 0 z v)
  rw [D_tx (show DifferentiableAt ℝ (fun x ↦ -x 0) z from (diff_proj 0).neg) (h.tx ha),
    D_tx h ha, D_const, dn, up, L,
    ← tx_single_zero, ← tx_neg, ← tx_smul, ← tx_add]
  simp

/-! ### Local identities -/

structure Interior (K : V 4 → M) (z : V 4) : Prop where
  pos : 0 < z 0
  vac : LocalVac 5 K z

namespace Interior

variable (h : Interior K z)
include h

theorem near : ∀ᶠ x in 𝓝 z, Interior K x := by
  filter_upwards [h.vac.eventually, (diff_proj 0).continuousAt.eventually
    (lt_mem_nhds h.pos)] using fun _ hv hp ↦ ⟨hp, hv⟩

lemma shape : Shape (K z) (z 0) := h.vac.shape.self_of_nhds
lemma fp : 0 < f (K z) := h.shape.f_pos
lemma sd : (σ (K z)).det ≠ 0 := h.shape.posDef.det_ne
lemma sym : (K z).IsSymm := h.shape.isSymm
lemma yn : yLoc z ≠ 0 := mul_ne_zero (ex_ne z) h.pos.ne'

lemma met : IsMetricAt 5 K z :=
  ⟨h.vac.cd, h.near.mono fun _ h' ↦ h'.sym, h.shape.lorentz.det_ne⟩
lemma m1 : IsMetricAt 1 K z := h.met.of_le (by decide)
lemma m2 : IsMetricAt 2 K z := h.met.of_le (by decide)
lemma m3 : IsMetricAt 3 K z := h.met.of_le (by decide)

lemma df : DifferentiableAt ℝ (f ∘ K) z :=
  (cd_f h.m1.contDiffAt).differentiableAt one_ne_zero
lemma db : DifferentiableAt ℝ (bsh ∘ K) z :=
  (cd_b h.m1.contDiffAt h.sd).differentiableAt one_ne_zero
lemma cN : ContDiffAt ℝ 5 (N K) z := cd_N h.met.contDiffAt (cd_proj 0) h.sd h.fp.ne'
lemma dN : DifferentiableAt ℝ (N K) z := h.cN.differentiableAt (by decide)

lemma physical : IsMetricAt 2 (physLoc K) z := by
  refine ⟨((cd_y.inv h.yn).pow 2).smul h.m2.contDiffAt,
    h.near.mono fun x hx ↦ hx.sym.smul _, ?_⟩
  rw [physLoc, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero h.yn))) h.met.det_ne

lemma bil_L (v : V 4) : bil (K z) L v = -(f (K z) * v 1) := by
  rw [L, bil_neg_left, h.shape.bil_Y]

lemma bil_N (v : V 4) : bil (K z) (N K z) v = v 0 + z 0 * v 1 := by
  rw [N, NF, bil_smul_left, h.shape.bil_nvec, inv_mul_cancel_left₀ h.fp.ne']

lemma t_eq : T K z = f (K z) • N K z := (smul_inv_smul₀ h.fp.ne' _).symm

omit h in
lemma dy (z v : V 4) : D yLoc z v = ex z * (v 0 + z 0 * v 1) := by
  change D (fun x ↦ ex x * x 0) z v = _
  rw [D_mul diff_ex (diff_proj 0), D_ex, D_proj]; rarith

lemma grad : gradUp K yLoc z = ex z • N K z := by
  refine ext_bil_left h.met.det_ne fun v ↦ ?_
  rw [bil_smul_left, h.bil_N, ← dy, bil_comm h.sym, D_sum]
  simp only [bil, dotProduct, mulVec, h.met.lower_gradUp, smul_eq_mul]

lemma scale_zero : scaleSlot K yLoc 0 z = 0 := by
  have h0 : D yLoc z (gradUp K yLoc z) = 0 := by
    rw [dy, h.grad, Pi.smul_apply, Pi.smul_apply, N0, N1, smul_eq_mul, smul_eq_mul]; rarith
  simp only [D_sum, smul_eq_mul] at h0
  rw [scaleSlot, zero_div, zero_add, Finset.sum_congr rfl (fun _ _ ↦ mul_comm ..), h0, zero_div]

variable [CurvatureAPI]

lemma einstein : EinsteinScaleAt K yLoc (fun _ ↦ 0) z := by
  refine ⟨h.m3, cd_y, contDiffAt_const, ?_⟩
  filter_upwards [h.near] with x hx
  have he : ∀ᶠ w in 𝓝 x, K w = yLoc w ^ 2 • physLoc K w := by
    filter_upwards [hx.near] with w hw
    rw [physLoc, inv_pow, smul_inv_smul₀ (pow_ne_zero 2 hw.yn)]
  rw [← hx.scale_zero, ← hx.m2.conformal_ricci_iff hx.physical cd_y hx.yn he]
  rw [zero_smul]
  exact hx.vac.vacuum.self_of_nhds

lemma cov_N (v w : V 4) :
    bil (K z) (cov K (N K) z v) w =
      -(v 1 * bil (K z) (N K z) w) - z 0 * bil (schouten K z) v w := by
  have e := cov_grad h.m1 cd_y v w
  rw [cov_smul K h.dN diff_ex (h.near.mono fun _ hx ↦ hx.grad), D_ex,
    bil_add_left, bil_smul_left, bil_smul_left, h.einstein.eq.eq_of_nhds,
    zero_smul, zero_sub, y_eq, bil_neg, bil_smul] at e
  apply mul_left_cancel₀ (ex_ne z)
  rarith [e]

omit [CurvatureAPI] in
lemma cov_T (v : V 4) :
    cov K (T K) z v = D (f ∘ K) z v • N K z + f (K z) • cov K (N K) z v :=
  cov_smul K h.dN h.df (h.near.mono fun _ hx ↦ hx.t_eq) v

omit [CurvatureAPI] in
lemma dK_L (v w : V 4) : bil (D K z v) L w = -(D (f ∘ K) z v * w 1) := by
  have e : (fun x ↦ bil (K x) L w) =ᶠ[𝓝 z] fun x ↦ (f ∘ K) x * -w 1 :=
    h.near.mono fun _ hx ↦ (hx.bil_L w).trans (mul_neg ..).symm
  have d := D_congr e v
  rw [D_bil (h.m1.contDiffAt.differentiableAt one_ne_zero)
    (differentiableAt_const _) (differentiableAt_const _),
    D_mul h.df (differentiableAt_const _)] at d
  simpa [D_const, bil_zero_left, bil_zero_right] using d

omit [CurvatureAPI] in
lemma cov_L (v w : V 4) :
    bil (K z) (cov K (fun _ ↦ L) z v) w =
      (bil (D K z L) v w - D (f ∘ K) z v * w 1 + D (f ∘ K) z w * v 1) / 2 := by
  rw [cov, D_const, zero_add, lower_christ h.sym h.met.det_ne, h.dK_L,
    bil_comm (d_sym h.m1 w), h.dK_L]
  rarith

lemma s_sym : (schouten K z).IsSymm := h.m2.isSymm_schouten

private lemma cov_T_up (v w : V 2) :
    bil (σ (K z)) (D (bsh ∘ K) z (up v)) w +
      bil (K z) (christApply K z (T K z) (up v)) (up w) =
      -(z 0 * f (K z) * bil (schouten K z) (up v) (up w)) := by
  have e := congrArg (fun u ↦ bil (K z) u (up w)) (h.cov_T (up v))
  rw [cov, D_T h.db, up0, zero_smul, zero_add, bil_add_left, bil_up,
    christ_comm h.m1, bil_add_left, bil_smul_left, bil_smul_left, h.cov_N,
    h.bil_N, up0, up1, up1] at e
  rw [e]
  rarith

lemma lie_eq (v w : V 2) :
    lie K z v w = z 0 * (bil (σ (pd 0 K z)) v w - 2 * f (K z) * bil (Saa K z) v w) := by
  have e : tx 0 (tx 1 (bsh (K z))) = T K z + z 0 • Pi.single 0 1 := by
    rw [T, nvec, ← tx_single_zero, ← tx_smul, ← tx_add]; simp
  change bil (D (σ ∘ K) z _) v w +
    bil _ (D _ z (up v)) w + bil _ v (D _ z (up w)) =
    _ * (_ - _ * bil (σ (schouten K z)) v w)
  rw [D_σ h.m1.contDiffAt, e, ← bil_up, D, map_add, map_smul]
  change bil (D K z (T K z) + z 0 • pd 0 K z) _ _ + _ + _ = _
  rw [bil_add, bil_smul, bil_up (pd 0 K z), metric_compat h.m1,
    bil_comm h.sym (up v), bil_comm h.shape.posDef.isSymm v, ← bil_up (schouten K z)]
  have e' := h.cov_T_up w v
  rw [bil_comm h.s_sym] at e'
  rarith [e', h.cov_T_up v w]

omit [CurvatureAPI] in
lemma diff_s : DifferentiableAt ℝ (schouten K) z :=
  (h.m3.schouten_contDiffAt (s := 1) le_rfl).differentiableAt one_ne_zero

private lemma cov_N_vector (v : V 4) :
    cov K (N K) z v =
      -(v 1 • N K z) - z 0 • ((K z)⁻¹ *ᵥ (schouten K z *ᵥ v)) := by
  refine ext_bil_left h.met.det_ne fun w ↦ ?_
  rw [h.cov_N, bil_sub_left, bil_neg_left, bil_smul_left, bil_smul_left,
    bil_comm h.sym (_ *ᵥ _), bil_comm h.s_sym]
  simp only [bil, mulVec_inv_mulVec₀ h.met.det_ne]

variable [BianchiAPI]

private lemma s_N_contract (j : I) :
    ∑ k, schouten K z k j * N K z k = 0 := by
  have e := h.einstein.ds j
  rw [pd_const, h.grad, eq_comm, neg_eq_zero] at e
  simp only [Pi.smul_apply, smul_eq_mul] at e
  apply (mul_eq_zero_iff_right (ex_ne z)).mp
  rw [← e]
  tensor_ring!

lemma s_N (v : V 4) : bil (schouten K z) v (N K z) = 0 := by
  simp only [bil, dotProduct, mulVec]
  tensor_ring! [h.s_N_contract, h.s_sym.apply]

private lemma dn_s (j l : I) :
    ∑ k, nabla K (schouten K) z l j k * N K z k =
      z 0 * ∑ p, ∑ q, schouten K z j p * (K z)⁻¹ p q * schouten K z q l := by
  have d := D_bil_cov K h.diff_s (differentiableAt_const (Pi.single j 1)) h.dN (Pi.single l 1)
  rw [D_zero (h.near.mono fun _ hx ↦ hx.s_N _), h.s_N, add_zero,
    h.cov_N_vector, bil_sub_right, bil_neg_right, bil_smul_right,
    h.s_N, mul_zero, neg_zero, zero_sub, bil_smul_right] at d
  replace d := sub_eq_zero.mp d.symm
  convert d using 1
  · simp only [Pi.single_apply]; tensor_ring!
  · simp only [bil, dotProduct, mulVec, Pi.single_apply]; tensor_ring!

end Interior

/-- Divided Weyl `weyl / y`; we use `ex dStar` in the system. -/
def dStar (K : V 4 → M) (z : V 4) : T4 4 := (yLoc z)⁻¹ • weyl K z

namespace Interior
variable (h : Interior K z)
include h

lemma cd_dStar : ContDiffAt ℝ 1 (dStar K) z :=
  (cd_y.inv h.yn).smul (h.m3.weyl_contDiffAt le_rfl)

variable [CurvatureAPI] [BianchiAPI]

private lemma curl (j k l : I) :
    nabla K (schouten K) z k j l =
      ex z * (∑ i, dStar K z i j k l * N K z i) + nabla K (schouten K) z l j k := by
  rw [← sub_eq_iff_eq_add]
  rw [← cotton, h.einstein.cotton_divided h.yn (W := dStar K z) rfl, h.grad]
  simp only [Pi.smul_apply]; tensor_ring!

lemma transport (j l : I) :
    ∑ k, nabla K (schouten K) z k j l * N K z k =
      ex z * (∑ i, ∑ k, dStar K z i j k l * N K z i * N K z k) +
      z 0 * ∑ p, ∑ q, schouten K z j p * (K z)⁻¹ p q * schouten K z q l := by
  conv_lhs => enter [2, k]; rw [h.curl]
  tensor_ring! [h.dn_s]

end Interior

/-! ### Trace transport

For the trace of the screen Schouten, we will trace in spacetime instead;
this lets us use compatibility and the transport identity directly. To
relate the traces we use a null decomposition for the inverse metric;
terms involving `N` drop out by the Hessian/scale identities.
-/

set_option genInjectivity true in
/-- Null-frame indices. -/
inductive Idx
  | L | N | S (a : Fin 2)
  deriving DecidableEq

instance : Fintype Idx where
  elems := {.L, .N, .S 0, .S 1}
  complete i := by
    cases i with
    | S a => fin_cases a <;> decide
    | _ => decide

lemma Idx.sum {R : Type} [AddCommMonoid R] (u : Idx → R) :
    ∑ i, u i = u .L + u .N + ∑ a, u (.S a) := by
  rw [show (Finset.univ : Finset Idx) = {.L, .N, .S 0, .S 1} from rfl]
  simp [Fin.sum_univ_two, add_assoc]

lemma inv_of_dual (m : M) (a b : Idx → V 4)
    (h : ∀ i j, bil m (a i) (b j) = if i = j then 1 else 0)
    (p q : I) :
    m⁻¹ p q = ∑ i, b i p * a i q := by
  let aa := Matrix.of a
  let bb := Matrix.of b
  have h1 : aa * (m * bbᵀ) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  have h2 : m * (bbᵀ * aa) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by decide)]
    exact h1
  rw [Matrix.inv_eq_right_inv h2]
  rfl

namespace Interior
variable (h : Interior K z)
include h

lemma bil_LL : bil (K z) L L = 0 := by simp [h.bil_L, L1]
lemma bil_NL : bil (K z) (N K z) L = -1 := by simp [h.bil_N, L0, L1]
lemma bil_LN : bil (K z) L (N K z) = -1 := by rw [bil_comm h.sym, h.bil_NL]
lemma bil_NN : bil (K z) (N K z) (N K z) = 0 := by rw [h.bil_N, N0, N1]; rarith
lemma bil_LS (a) : bil (K z) L (up a) = 0 := by simp [h.bil_L, up1]
lemma bil_NS (a) : bil (K z) (N K z) (up a) = 0 := by simp [h.bil_N, up0, up1]
lemma bil_SL (a) : bil (K z) (up a) L = 0 := by rw [bil_comm h.sym, h.bil_LS]
lemma bil_SN (a) : bil (K z) (up a) (N K z) = 0 := by rw [bil_comm h.sym, h.bil_NS]

private lemma null_inv (a b : A → V 2)
    (he : ∀ i j, bil (σ (K z)) (a i) (b j) = if i = j then 1 else 0)
    (p q : I) :
    (K z)⁻¹ p q = -N K z p * L q + -L p * N K z q +
      ∑ i, up (b i) p * up (a i) q := by
  let u : Idx → V 4 | .L => L | .N => N K z | .S i => up (a i)
  let v : Idx → V 4 | .L => -N K z | .N => -L | .S i => up (b i)
  have hv : ∀ i j, bil (K z) (u i) (v j) = if i = j then 1 else 0 := by
    rintro (_|_|_) (_|_|_) <;> simp [u, v, bil_neg_right, h.bil_LN, h.bil_NL, h.bil_NN,
      h.bil_LL, h.bil_LS, h.bil_NS, h.bil_SL, h.bil_SN, bil_up, he]
  rw [inv_of_dual _ _ _ hv, Idx.sum]; rfl

variable [CurvatureAPI] [BianchiAPI]

private lemma traces :
    trS K z = ((K z)⁻¹ * schouten K z).trace ∧
    (((σ (K z))⁻¹ * Saa K z) ^ 2).trace = (((K z)⁻¹ * schouten K z) ^ 2).trace := by
  let a : A → V 2 := ((σ (K z))⁻¹ : Mat 2 2)
  let b : A → V 2 := fun i ↦ Pi.single i 1
  have app (m : Mat 2 2) (i j : A) : bil m (a i) (b j) = ∑ p, (σ (K z))⁻¹ i p * m p j := by
    simp only [bil, mulVec, dotProduct, a, b, Pi.single_apply]
    tensor_ring!
  have dual (i j : A) : bil (σ (K z)) (a i) (b j) = if i = j then 1 else 0 := by
    rw [app, inv_mul_delta h.sd]
  have e (i j : A) : ∑ p, ∑ q, up (a i) p * schouten K z p q * up (b j) q =
      ∑ r, (σ (K z))⁻¹ i r * Saa K z r j := by
    rw [← app, Saa, ← bil_up]
    simp only [bil, mulVec, dotProduct]; tensor_ring!
  constructor <;>
    simp only [trS, sq, trace, diag_apply, Matrix.mul_apply, h.null_inv a b dual] <;>
    tensor_ring! [h.s_N_contract, e, h.s_sym.apply]

private lemma pd_trS (k : I) :
    pd k (trS K) z = ∑ i, ∑ j, (K z)⁻¹ i j * nabla K (schouten K) z k j i := by
  have e : trS K =ᶠ[𝓝 z] fun x ↦ ∑ i, ((K x)⁻¹ * schouten K x) i i :=
    h.near.mono fun _ hx ↦ hx.traces.1
  have di := (h.m1.contDiffAt.matrix_inv h.met.det_ne).differentiableAt one_ne_zero
  have dm := di.matrix_mul h.diff_s
  rw [e.pd_eq, pd_fun_sum (fun i _ ↦ dm.matrix_elem i i)]
  simp only [pd_matrix_elem dm, pd_matrix_mul di h.diff_s]
  simp only [Matrix.add_apply, Matrix.mul_apply,
    h.m1.pd_inv, nabla]
  tensor_ring!

lemma trace_eq :
    D (trS K) z (T K z) = z 0 * f (K z) * (((σ (K z))⁻¹ * Saa K z) ^ 2).trace := by
  have tw (i k : I) : ∑ j, ∑ l, (K z)⁻¹ l j * dStar K z i j k l = 0 := by
    simp only [dStar, Pi.smul_apply]
    tensor_ring! [h.m2.weyl_skew_left, h.m2.weyl_skew_right, h.m2.trace_weyl]
  rw [h.traces.2, D_sum, h.t_eq]
  simp only [Pi.smul_apply, h.pd_trS, sq, trace, diag_apply, Matrix.mul_apply]
  tensor_ring! [h.transport, tw]

end Interior

theorem makeTransport [CurvatureAPI] [BianchiAPI] : TransportAPI where
  lie_eq hz hv := Interior.lie_eq ⟨hz, hv.of_le (by decide)⟩
  trace_eq hz hv := Interior.trace_eq ⟨hz, hv.of_le (by decide)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Sys.makeTransport

/-! ### Commutator of covariant derivatives -/

lemma cd_bil {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {m : F → Mat n n} {x : F} {u v : F → V n} (hm : ContDiffAt ℝ r m x)
    (hu : ContDiffAt ℝ r u x) (hv : ContDiffAt ℝ r v x) :
    ContDiffAt ℝ r (fun y ↦ bil (m y) (u y) (v y)) x := by
  have hai := contDiffAt_pi.mp hu
  have hbi := contDiffAt_pi.mp (hm.matrix_mulVec hv)
  unfold bil dotProduct
  exact ContDiffAt.sum fun i _ ↦ (hai i).mul (hbi i)

namespace Commutator

def B (K : V 4 → M) (a : VF) (k i : I) (z : V 4) :=
  pd k a z i + ∑ j, christ K z i k j * a z j

lemma cov_eq (a : VF) (v : V 4) (i : I) :
    cov K a z v i = ∑ k, v k * B K a k i z := by
  simp only [cov, D_sum, christApply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, B]
  tensor_ring!

variable (h : IsMetricAt 2 K z) {a : VF} (ha : ContDiffAt ℝ 2 a z)
include h ha

lemma cb (k i) : ContDiffAt ℝ 1 (B K a k i) z := by
  have hc := h.christ_contDiffAt (s := 1) le_rfl
  have hau := ha.of_le (show 1 ≤ (2 : ℕ∞ω) by decide)
  simp only [contDiffAt_pi] at hc hau
  exact (contDiffAt_pi.mp (ha.pd (m := 1) k le_rfl) i).add
    (ContDiffAt.sum fun j _ ↦ (hc i k j).mul (hau j))

lemma cd_cov {v : VF} (hv : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun x ↦ cov K a x (v x)) z := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  simp only [cov_eq]
  exact ContDiffAt.sum fun k _ ↦ (contDiffAt_pi.mp hv k).mul (cb h ha k i)

lemma pb (k i l : I) :
    pd l (B K a k i) z =
      pd l (pd k a) z i + ∑ j, (pd l (christ K) z i k j * a z j +
        christ K z i k j * pd l a z j) := by
  have hc := (h.christ_contDiffAt (s := 1) le_rfl).differentiableAt one_ne_zero
  have hc1 := differentiableAt_pi.mp hc i
  have hc2 := differentiableAt_pi.mp hc1 k
  have hc3 := differentiableAt_pi.mp hc2
  have da := ha.differentiableAt (by decide)
  have dk := (ha.pd (m := 1) k le_rfl).differentiableAt one_ne_zero
  have dai := differentiableAt_pi.mp da
  have hm (j) : DifferentiableAt ℝ (fun x ↦ christ K x i k j * a x j) z :=
    (hc3 j).mul (dai j)
  unfold B
  rw [pd_fun_add (differentiableAt_pi.mp dk i) (DifferentiableAt.fun_sum (fun j _ ↦ hm j)),
    pd_apply dk, pd_fun_sum (fun j _ ↦ hm j)]
  simp only [pd_fun_mul (hc3 _) (dai _), pd_apply da, pd_apply hc2, pd_apply hc1, pd_apply hc]

def C (K : V 4 → M) (a : VF) (z : V 4) (k l i : I) :=
  pd k (B K a l i) z + ∑ j, christ K z i k j * B K a l j z

lemma curl (k l i : I) :
    C K a z k l i - C K a z l k i = ∑ j, riemannUp K z i j k l * a z j := by
  rw [C, C, pb h ha, pb h ha, pd_comm ha]
  simp only [B, riemannUp]
  tensor_ring!

lemma second {v : VF} (hv : ContDiffAt ℝ 1 v z) (u : V 4) (i : I) :
    cov K (fun x ↦ cov K a x (v x)) z u i =
      (∑ l, D v z u l * B K a l i z) +
      ∑ k, ∑ l, u k * v z l * C K a z k l i := by
  have dv := hv.differentiableAt one_ne_zero
  have dvi := differentiableAt_pi.mp dv
  have dc := (cd_cov h ha hv).differentiableAt one_ne_zero
  have db (l) := (cb h ha l i).differentiableAt one_ne_zero
  have dm (l) : DifferentiableAt ℝ (fun x ↦ v x l * B K a l i x) z := (dvi l).mul (db l)
  rw [cov, Pi.add_apply, ← D_app dc]
  simp only [christApply, cov_eq, D_sum, pd_fun_sum (fun l _ ↦ dm l),
    pd_fun_mul (dvi _) (db _), pd_apply dv, Finset.sum_apply, Pi.smul_apply, C]
  tensor_ring!

lemma comm [CurvatureAPI] {u v : VF} (hu : ContDiffAt ℝ 1 u z) (hv : ContDiffAt ℝ 1 v z) :
    cov K (fun x ↦ cov K a x (v x)) z (u z) =
      riemannOp K z (a z) (u z) (v z) +
      cov K (fun x ↦ cov K a x (u x)) z (v z) +
      cov K a z (cov K v z (u z) - cov K u z (v z)) := by
  have br : cov K v z (u z) - cov K u z (v z) = D v z (u z) - D u z (v z) := by
    rw [cov, cov, christ_comm (h.of_le (by decide)), add_sub_add_right_eq_sub]
  ext i
  rw [Pi.add_apply, Pi.add_apply, second h ha hv, second h ha hu, br, cov_eq]
  conv_lhs =>
    enter [2, 2, k, 2, l]
    rw [sub_eq_iff_eq_add.mp (curl h ha k l i)]
  simp only [Pi.sub_apply, riemannOp]
  tensor_ring!

end Commutator

/-! ### The parallel screen frame -/

def Idx.dual : Idx → Idx
  | .L => .N
  | .N => .L
  | .S a => .S a

def Idx.sign : Idx → ℝ
  | .L | .N => -1
  | .S _ => 1

lemma Idx.dual_dual (i : Idx) : i.dual.dual = i := by cases i <;> rfl

def gram (i j : Idx) : ℝ := if j = i.dual then i.sign else 0

structure Data where
  K : V 4 → M
  E : V 4 → Mat 2 2

def basis (Y : ℝ) (m : M) (e : Mat 2 2) : Idx → V 4
  | .L => L
  | .N => NF Y m
  | .S a => up (e a)

/-- Frame vector fields. -/
def e (i : Idx) (X : Data) (z : V 4) : V 4 :=
  basis (z 0) (X.K z) (X.E z) i

lemma e_L (X : Data) : e .L X = fun _ ↦ L := rfl
lemma e_N (X : Data) : e .N X = N X.K := rfl
lemma e_S (X : Data) (a : A) : e (.S a) X = fun z ↦ up (X.E z a) := rfl

def conn (i j : Idx) (X : Data) (z : V 4) : V 4 :=
  cov X.K (e j X) z (e i X z)

def Γ (i j k : Idx) (X : Data) (z : V 4) : ℝ :=
  bil (X.K z) (conn i j X z) (e k X z)

def S (i j : Idx) (X : Data) (z : V 4) : ℝ :=
  bil (schouten X.K z) (e i X z) (e j X z)

def coframe (m : M) (e : Mat 2 2) : Mat 2 2 := σ m * eᵀ

def E (a b : A) (X : Data) (z : V 4) := X.E z a b
def H (a b : A) (X : Data) (z : V 4) := coframe (X.K z) (X.E z) a b
def F (X : Data) (z : V 4) := Real.log (f (X.K z))
def b (a : A) (X : Data) (z : V 4) := bsh (X.K z) a

abbrev Field := Data → V 4 → ℝ

def diff (i : Idx) (u : Field) (X : Data) (z : V 4) : ℝ :=
  D (u X) z (e i X z)

structure Physical (X : Data) (z : V 4) : Prop extends Interior X.K z where
  cd_frame : ContDiffAt ℝ 5 X.E z
  ortho_nb : ∀ᶠ w in 𝓝 z, Ortho (X.K w) (X.E w)
  parallel_nb : ∀ᶠ w in 𝓝 z, Parallel X.K X.E w

namespace Physical
variable {X : Data}

lemma mk' (hp : 0 < z 0) (h : Framed 5 X.K X.E z) : Physical X z :=
  ⟨⟨hp, h.toLocalVac⟩, h.cd_frame, h.ortho, h.parallel⟩

variable (h : Physical X z)
include h

lemma framed : Framed 5 X.K X.E z :=
  ⟨h.vac, h.cd_frame, h.ortho_nb, h.parallel_nb⟩

lemma near : ∀ᶠ x in 𝓝 z, Physical X x := by
  filter_upwards [h.toInterior.near, h.framed.eventually] using fun _ hx ↦ mk' hx.pos

lemma ortho : Ortho (X.K z) (X.E z) := h.ortho_nb.self_of_nhds

lemma pair (i j : Idx) :
    bil (X.K z) (e i X z) (e j X z) = gram i j := by
  cases i <;> cases j <;>
    simp [e_L, e_N, e_S, gram, Idx.sign, Idx.dual, h.bil_LL, h.bil_LN,
      h.bil_NL, h.bil_NN, h.bil_LS, h.bil_NS, h.bil_SL, h.bil_SN, bil_up]
  rename_i i j
  simp only [eq_comm (a := j)]
  rw [← Matrix.one_apply, ← h.ortho, Matrix.mul_assoc]
  rfl

lemma inv_eq (p q : I) :
    (X.K z)⁻¹ p q = ∑ i, i.sign * e i.dual X z p * e i X z q := by
  refine inv_of_dual _ (fun i ↦ e i X z) (fun i ↦ i.sign • e i.dual X z) ?_ p q
  intro i j
  rw [bil_smul_right, h.pair, gram]
  by_cases he : i = j
  · subst j; cases i <;> simp [Idx.sign]
  have ih := Function.Involutive.injective Idx.dual_dual
  rw [ite_eq_right (ih.ne (Ne.symm he)), ite_eq_right he, mul_zero]

lemma decompose (v : V 4) (p : I) :
    ∑ i, i.sign * bil (X.K z) v (e i X z) * e i.dual X z p = v p := by
  have inv (a b : I) := (h.inv_eq a b).symm
  simp only [bil, dotProduct, mulVec]
  tensor_ring! [h.sym.apply, inv, inv_mul_delta h.met.det_ne]

lemma conn_eq (i j : Idx) (p : I) :
    conn i j X z p = ∑ k, k.sign * Γ i j k X z * e k.dual X z p :=
  (h.decompose (conn i j X z) p).symm

lemma cd_E (a b : A) : ContDiffAt ℝ 5 (E a b X) z := h.cd_frame.matrix_elem a b

lemma cd_e (i : Idx) : ContDiffAt ℝ 2 (e i X) z := by
  cases i with
  | L => exact contDiffAt_const
  | N => exact h.cN.of_le (by decide)
  | S a =>
    rw [e_S]
    exact contDiffAt_const.tx (contDiffAt_const.tx
      (contDiffAt_pi.mpr fun b ↦ (h.cd_E a b).of_le (by decide)))

lemma ce1 (i) : ContDiffAt ℝ 1 (e i X) z := (h.cd_e i).of_le (by decide)
lemma de (i) : DifferentiableAt ℝ (e i X) z := (h.ce1 i).differentiableAt one_ne_zero

lemma cd_conn (i j) : ContDiffAt ℝ 1 (conn i j X) z :=
  Commutator.cd_cov h.m2 (h.cd_e j) (h.ce1 i)

lemma cd_Γ (i j k) : ContDiffAt ℝ 1 (Γ i j k X) z :=
  cd_bil h.m1.contDiffAt (h.cd_conn i j) (h.ce1 k)

private lemma comm_slot (m i j k) :
    bil (X.K z)
      (cov X.K (e j X) z (conn m i X z - conn i m X z)) (e k X z) =
      ∑ p, p.sign * (Γ m i p X z - Γ i m p X z) * Γ p.dual j k X z := by
  let u := fun v ↦ bil (X.K z) (cov X.K (e j X) z v) (e k X z)
  have eq (p) : Γ p j k X z = u (e p X z) := rfl
  simp only [eq]
  simp only [u, bil, dotProduct, mulVec, Commutator.cov_eq, Pi.sub_apply, h.conn_eq]
  tensor_ring!

private lemma conn_pair (i j m k) :
    bil (X.K z) (conn i j X z) (conn m k X z) =
      ∑ p, p.sign * Γ m k p X z * Γ i j p.dual X z := by
  conv_lhs =>
    simp only [bil, dotProduct, mulVec]
    enter [2, _, 2, 2, _, 2]; rw [h.conn_eq]
  simp only [Γ, bil, dotProduct, mulVec]
  tensor_ring!

variable [CurvatureAPI]

lemma skew (i j k) : Γ i j k X z = -Γ i k j X z := by
  have d := D_metric h.m1 (h.de j) (h.de k) (e i X z)
  have hp : (fun x ↦ bil (X.K x) (e j X x) (e k X x)) =ᶠ[𝓝 z] fun _ ↦ gram j k :=
    h.near.mono fun _ hx ↦ hx.pair j k
  rw [D_congr hp, D_const, bil_comm h.sym (e j X z)] at d
  exact eq_neg_of_add_eq_zero_left d.symm

lemma diag (i j) : Γ i j j X z = 0 := by rarith [h.skew i j j]

private lemma Dconn (m i j k) :
    diff m (Γ i j k) X z =
      bil (X.K z) (cov X.K (conn i j X) z (e m X z)) (e k X z) +
      bil (X.K z) (conn i j X z) (conn m k X z) :=
  D_metric h.m1 ((h.cd_conn i j).differentiableAt one_ne_zero) (h.de k) _

lemma cartan (m i j k) :
    diff m (Γ i j k) X z =
      diff i (Γ m j k) X z +
      riemannApply X.K z (e k X z) (e j X z) (e m X z) (e i X z) +
      ∑ p, p.sign *
        ((Γ m i p X z - Γ i m p X z) * Γ p.dual j k X z +
          Γ m k p X z * Γ i j p.dual X z - Γ i k p X z * Γ m j p.dual X z) := by
  have c :
      cov X.K (conn i j X) z (e m X z) =
        riemannOp X.K z (e j X z) (e m X z) (e i X z) +
        cov X.K (conn m j X) z (e i X z) +
        cov X.K (e j X) z (conn m i X z - conn i m X z) :=
    Commutator.comm h.m2 (h.cd_e j) (h.ce1 m) (h.ce1 i)
  rw [h.Dconn, h.Dconn, c, bil_add_left, bil_add_left,
    bil_comm h.sym, bil_riemannOp, h.comm_slot, h.conn_pair, h.conn_pair]
  tensor_ring!

lemma S_sym (i j) : S i j X z = S j i X z := bil_comm h.s_sym _ _
lemma S_N [BianchiAPI] (i) : S i .N X z = 0 := h.s_N _

lemma Γ_NL (i) : Γ i .N .L X z = e i X z 1 - z 0 * S i .L X z := by
  rw [Γ, S, conn, e_N, e_L, h.cov_N, h.bil_NL]
  rarith

lemma Γ_NS (i a) : Γ i .N (.S a) X z = -(z 0 * S i (.S a) X z) := by
  rw [Γ, S, conn, e_N, e_S, h.cov_N, h.bil_NS]
  rarith

omit [CurvatureAPI] in
lemma Γ_LLS (a) : Γ .L .L (.S a) X z = 0 := by
  rw [Γ, conn, e_L, e_S, h.cov_L, h.dK_L]
  simp only [up1, L1]
  rarith

omit h [CurvatureAPI] in
lemma e1 {i : Idx} (hi : i ≠ .N) : e i X z 1 = 0 := by
  cases i <;> simp_all [e_L, e_S, L1, up1]

lemma diff_F (i) (hi : i ≠ .N) :
    diff i F X z = Γ .N .L i X z + Γ i .N .L X z := by
  have d : diff i F X z = (f (X.K z))⁻¹ * D (f ∘ X.K) z (e i X z) := by
    change fderiv ℝ (fun x ↦ Real.log ((f ∘ X.K) x)) z (e i X z) = _
    rw [(h.df.hasFDerivAt.log h.fp.ne').fderiv]
    rfl
  rw [d, h.skew i]
  unfold Γ conn
  rw [e_L, e_N, h.cov_L, h.cov_L, e1 hi, N1, bil_comm (d_sym h.m1 L)]
  rarith

lemma LF : diff .L F X z = -(z 0 * S .L .L X z) := by
  rw [h.diff_F .L (by decide), h.diag, h.Γ_NL, e_L]
  simp only [L1]
  rarith

omit [CurvatureAPI] in
private lemma χ (a b) :
    Γ (.S a) .L (.S b) X z =
      bil (σ (D X.K z L)) (X.E z a) (X.E z b) / 2 := by
  rw [Γ, conn, e_L, e_S, e_S, h.cov_L]
  simp only [up1, bil_up]
  rarith

private lemma bracket_L (U : VF) (a : A) :
    bil (X.K z) (cov X.K U z L) (e (.S a) X z) =
      bil (X.K z) (D U z L) (e (.S a) X z) +
      bil (X.K z) (cov X.K (e .L X) z (U z)) (e (.S a) X z) := by
  simp only [cov, bil_add_left, e_L, D_const, zero_add]
  rw [christ_comm h.m1]

omit [CurvatureAPI] in
lemma screen_expansion (v : V 2) (i : A) :
    ∑ a, bil (X.K z) (up v) (e (.S a) X z) * E a i X z = v i := by
  have hy := h.decompose (up v) i.succ.succ
  simp only [Idx.sum, Idx.dual, Idx.sign, e_L, e_N, e_S, h.bil_SL, h.bil_SN,
    mul_zero, zero_mul, zero_add, one_mul] at hy
  simpa only [e_S, E, up, tx_succ] using hy

private lemma bpair (a) :
    bil (X.K z) (up (D (bsh ∘ X.K) z L)) (e (.S a) X z) =
      f (X.K z) * (Γ .L .N (.S a) X z - Γ .N .L (.S a) X z) := by
  have eq := h.bracket_L (T X.K) a
  have c :
      cov X.K (e .L X) z (T X.K z) =
        f (X.K z) • conn .N .L X z := by
    simp only [conn, cov, e_L, D_const, zero_add, e_N]
    rw [h.t_eq, christApply_smul_left]
  rw [h.cov_T, D_T h.db, c] at eq
  simp only [bil_add_left, bil_smul_left, e_S, h.bil_NS, h.bil_LS, mul_zero, zero_add] at eq
  replace eq :
      f (X.K z) * Γ .L .N (.S a) X z =
      bil (X.K z) (up (D (bsh ∘ X.K) z L)) (e (.S a) X z) +
      f (X.K z) * Γ .N .L (.S a) X z := eq
  rarith [eq]

lemma Lb (i) :
    diff .L (b i) X z =
      ∑ a, f (X.K z) * (Γ .L .N (.S a) X z - Γ .N .L (.S a) X z) * E a i X z := by
  change D (fun x ↦ (bsh ∘ X.K) x i) z L = _
  rw [D_app h.db, ← h.screen_expansion (D _ _ _)]
  simp only [h.bpair]

omit [CurvatureAPI] in
lemma dE : DifferentiableAt ℝ X.E z := h.cd_frame.differentiableAt (by decide)

omit [CurvatureAPI] in
private lemma e_pair (a b : A) :
    bil (X.K z) (up (D X.E z L a)) (e (.S b) X z) =
      -Γ (.S a) .L (.S b) X z := by
  rw [h.χ, e_S, bil_up, ← D_σ h.m1.contDiffAt, D_L, D_L, h.parallel_nb.self_of_nhds]
  simp only [bil, dotProduct, mulVec, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply]
  tensor_ring! [inv_mul_delta h.sd]

omit [CurvatureAPI] in
lemma LE (a i) :
    diff .L (E a i) X z = ∑ b, -Γ (.S a) .L (.S b) X z * E b i X z := by
  rw [diff, e_L]
  change D (fun x ↦ X.E x a i) z L = _
  rw [D_entry h.dE, ← h.screen_expansion (D X.E z L a)]
  simp only [h.e_pair]

omit h [CurvatureAPI] in
lemma D_screen (he : DifferentiableAt ℝ X.E z) (a) (v) :
    D (e (.S a) X) z v = up (D X.E z v a) := by
  have hr : DifferentiableAt ℝ (fun x ↦ X.E x a) z :=
    differentiableAt_pi.mpr fun i ↦ he.matrix_elem a i
  rw [e_S, D_up hr]
  congr 1
  funext i
  rw [← D_app hr, D_entry he]

lemma Γ_LSS (a b) : Γ .L (.S a) (.S b) X z = 0 := by
  rw [Γ, conn, show e .L X z = L from rfl, h.bracket_L, D_screen h.dE, h.e_pair]
  exact neg_add_cancel _

lemma Γ_L (j : Idx) (a : A) (hj : j ≠ .N) : Γ .L j (.S a) X z = 0 := by
  cases j with
  | L => exact h.Γ_LLS _
  | N => contradiction
  | S b => exact h.Γ_LSS _ _

lemma LΓ (i j : Idx) (a : A) (hj : j ≠ .N) :
    diff .L (Γ i j (.S a)) X z =
      riemannApply X.K z (e (.S a) X z) (e j X z) (e .L X z) (e i X z) +
      ∑ p, p.sign *
        ((Γ .L i p X z - Γ i .L p X z) * Γ p.dual j (.S a) X z +
          Γ .L (.S a) p X z * Γ i j p.dual X z - Γ i (.S a) p X z * Γ .L j p.dual X z) := by
  have d : diff i (Γ .L j (.S a)) X z = 0 := D_zero (h.near.mono fun _ hx ↦ hx.Γ_L j a hj) _
  rw [h.cartan, d, zero_add]

end Physical

lemma cd_H {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {m : G → M}
    {x : G} {a : G → Mat 2 2} (hm : ContDiffAt ℝ r m x) (ha : ContDiffAt ℝ r a x) :
    ContDiffAt ℝ r (fun y ↦ coframe (m y) (a y)) x :=
  (cd_σ hm).matrix_mul ha.matrix_transpose

lemma cd_basis {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : G → ℝ} {m : G → M} {x : G} {a : G → Mat 2 2}
    (hy : ContDiffAt ℝ r Y x) (hm : ContDiffAt ℝ r m x) (ha : ContDiffAt ℝ r a x)
    (hd : (σ (m x)).det ≠ 0) (hp : f (m x) ≠ 0) (i) :
    ContDiffAt ℝ r (fun y ↦ basis (Y y) (m y) (a y) i) x := by
  cases i with
  | L => exact contDiffAt_const
  | N => exact cd_N hm hy hd hp
  | S j =>
    exact contDiffAt_const.tx (contDiffAt_const.tx
      (contDiffAt_pi.mpr fun b ↦ ha.matrix_elem j b))

lemma D_finset {ι : Type} [Fintype ι] {u : ι → V 4 → ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (u i) z) (v : V 4) :
    D (fun x ↦ ∑ i, u i x) z v = ∑ i, D (u i) z v := by
  simp only [D_sum, pd_fun_sum (fun i _ ↦ hu i)]
  tensor_ring!

namespace Physical
variable {X : Data} (h : Physical X z)
include h

lemma cdH (a b) : ContDiffAt ℝ 5 (H a b X) z :=
  (cd_H h.met.contDiffAt h.cd_frame).matrix_elem _ _

lemma cdb (a) : ContDiffAt ℝ 5 (b a X) z := contDiffAt_pi.mp (cd_b h.met.contDiffAt h.sd) a

lemma cdF : ContDiffAt ℝ 5 (F X) z := (cd_f h.met.contDiffAt).log h.fp.ne'

lemma expF : Real.exp (F X z) = f (X.K z) := Real.exp_log h.fp

lemma EH : X.E z * coframe (X.K z) (X.E z) = 1 := by rw [coframe, ← Matrix.mul_assoc, h.ortho]
lemma HE : coframe (X.K z) (X.E z) * X.E z = 1 := mul_eq_one_comm.mp h.EH

lemma sigma_eq : σ (X.K z) = coframe (X.K z) (X.E z) * (coframe (X.K z) (X.E z))ᵀ := by
  nth_rw 2 [coframe]
  rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, h.HE, Matrix.one_mul,
    h.shape.posDef.isSymm.eq]

lemma EH_sum (a b) : ∑ i, E a i X z * H i b X z = if a = b then 1 else 0 := by
  rw [← Matrix.one_apply, ← h.EH]; rfl

lemma HE_sum (i j) : ∑ a, H i a X z * E a j X z = if i = j then 1 else 0 := by
  rw [← Matrix.one_apply, ← h.HE]; rfl

lemma LH (i b) :
    diff .L (H i b) X z = ∑ a, H i a X z * Γ (.S a) .L (.S b) X z := by
  have step (j) :
      ∑ a, diff .L (H i a) X z * E a j X z =
      - ∑ a, H i a X z * diff .L (E a j) X z := by
    have e : (fun x ↦ ∑ a, H i a X x * E a j X x) =ᶠ[𝓝 z]
        fun _ ↦ (if i = j then 1 else 0) :=
      h.near.mono fun _ hx ↦ hx.HE_sum i j
    have d := D_congr e L
    have h₁ (a) := (h.cdH i a).differentiableAt (by decide)
    have h₂ (a) := (h.cd_E a j).differentiableAt (by decide)
    have hm (a) : DifferentiableAt ℝ (fun x ↦ H i a X x * E a j X x) z :=
      (h₁ a).mul (h₂ a)
    simp only [D_const, D_finset hm, D_mul (h₁ _) (h₂ _), Finset.sum_add_distrib] at d
    exact eq_neg_of_add_eq_zero_left d
  calc
    _ = ∑ j, (∑ a, diff .L (H i a) X z * E a j X z) * H j b X z := by
      tensor_ring! [h.EH_sum]
    _ = _ := by simp only [step, h.LE]; tensor_ring! [h.EH_sum]

end Physical

/-! ### Regular boundary

On the boundary of a regular reference solution, the rotation coefficient
`Γ N A B` vanishes. Here we must allow any extension across the boundary;
symmetry is not assumed off of the boundary.
-/

private lemma D_boundary {v : V 4} (hz : z 0 = 0) (hv : v 0 = 0) {a : V 4 → ℝ}
    (ha : DifferentiableAt ℝ a z) (h : ∀ᶠ x in 𝓝 z, x 0 = 0 → a x = 0) :
    D a z v = 0 := by
  have line : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have c : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using line.continuousAt.tendsto
  refine (ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)).unique
    ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [c.eventually h] with t ht
  exact ht (by simp [hz, hv])

private lemma nvec_zero_zero : nvec 0 0 = Pi.single 1 1 := by
  rw [nvec, tx_single_zero, neg_zero, tx_single_succ]; rfl

private lemma t_scr {X : Data} (h : RegularBoundary X.K X.E z) (v w : V 2) :
    bil (D X.K z (up v)) (Pi.single 1 1) (up w) = 0 := by
  have d : D (fun x ↦ bil (X.K x) (Pi.single 1 1) (up w)) z (up v) = 0 := by
    refine D_boundary h.boundary (up0 v)
      ((cd_bil h.cd contDiffAt_const contDiffAt_const).differentiableAt (by decide)) ?_
    filter_upwards [h.shape] with x hx hx0
    obtain ⟨hs, hb⟩ := hx hx0
    simpa [hx0, hb, nvec_zero_zero, up0] using hs.bil_nvec (up w)
  rw [D_bil (h.cd.differentiableAt (by decide))
    (differentiableAt_const _) (differentiableAt_const _)] at d
  simpa [D_const, bil_zero_left, bil_zero_right] using d

lemma Γ_boundary {X : Data} (h : RegularBoundary X.K X.E z) (a b) :
    Γ .N (.S a) (.S b) X z = 0 := by
  obtain ⟨hs, hb⟩ := h.shape.self_of_nhds h.boundary
  have c (v w : V 2) :
      bil (X.K z) (christApply X.K z (Pi.single 1 1) (up v)) (up w) = 0 := by
    have st : D (σ ∘ X.K) z (Pi.single 1 1) = 0 := h.station
    rw [lower_christ hs.isSymm hs.lorentz.det_ne, t_scr h, t_scr h, bil_up,
      ← D_σ (h.cd.of_le (by decide)), st]
    simp [bil]
  have dz : D X.E z (N X.K z) = 0 := by
    rw [D, N, NF, hb, h.boundary, nvec_zero_zero, map_smul]
    change _ • pd 1 X.E z = _
    rw [h.station_frame, smul_zero]
  have ez : D (e (.S a) X) z (N X.K z) = 0 := by
    rw [Physical.D_screen (h.frame_cd.differentiableAt (by decide)), dz]
    change up 0 = 0
    simp [up]
  rw [Γ, conn, cov, e_N, ez, zero_add, N, NF, hb, h.boundary, nvec_zero_zero,
    christApply_smul_left, bil_smul_left]
  simp only [e_S, c, mul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys
