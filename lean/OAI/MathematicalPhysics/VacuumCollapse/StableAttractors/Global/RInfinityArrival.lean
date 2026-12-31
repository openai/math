module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityShore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasNear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Geodesic arrivals at Scri and the underlying conformal geometry

[V] R2.2; also ingredients for R2.6 (positive expansion), R4 (collar transition).
See `FarAPI` for physical-side outputs.

* `Conf`: Hessians, conformal formulas.
* `Far.OK`: identities on the far piece. Optical Hessian bounds via screen
  (`optical_bound`, `expansion`).
* `Far.Arrival`: a causal geodesic arriving at Scri is affinely complete,
  null, and arrives transversely (in the conformal metric).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate
open Set Filter Topology

/-!
## Hessians and conformal formulas for the analysis at infinity

Coordinate calculations used in V.R2, R4. In particular, along a physical
geodesic the conformal affine momentum satisfies a simple conformal
transport equation.
-/

section
namespace Conf
open scoped TensRing

open Coord

variable {n : ℕ}

/-- Squared norm of the gradient. -/
def gradSq (h : X n → Mat n) (f : X n → ℝ) (x : X n) : ℝ :=
  (h x).inv.bil (gradCov f x) (gradCov f x)

variable {h : X n → Mat n} {f : X n → ℝ} {x : X n} {k : ℕ∞}

lemma co_dot (f : X n → ℝ) (x v : X n) : gradCov f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [dotProduct_comm, fderiv_eq_sum]; rfl

lemma c_grad (hh : MetricAt k h x) (hf : CAt (k+1) f x) : CAt k (gradVec h f) x :=
  gradVec_reg hh.reg hh.det hf

lemma c_gradSq (hh : MetricAt k h x) (hf : CAt (k+1) f x) : CAt k (gradSq h f) x :=
  (hh.reg.matInv hh.det).bil (gradCov_reg hf) (gradCov_reg hf)

lemma grad_bil (hh : MetricAt k h x) (f : X n → ℝ) (v : X n) :
    (h x).bil (gradVec h f x) v = fderiv ℝ f x v :=
  (hh.isMetric.bil_inv_mv_left ..).trans (co_dot ..)

lemma gradSq_eq (h : X n → Mat n) (f : X n → ℝ) (x : X n) :
    gradSq h f x = fderiv ℝ f x (gradVec h f x) :=
  (Mat.bil_eq_dot ..).trans (co_dot ..)

section Path

variable {p : ℝ → X n} {I : Set ℝ} {t : ℝ} {v : X n}

lemma co_cov (h : X n → Mat n) (hf : CAt 2 f (p t)) (hp : HasDerivWithinAt p v I t) :
    CoAt h (p t) v (gradCov f ∘ p) ((hess h f (p t)).tp.mv v) I t := by
  refine ((gradCov_reg (k := 1) hf).diff1.hasFDerivAt.comp_hasDerivWithinAt t hp).congr_deriv ?_
  ext j
  rw [fderiv_eq_sum, Finset.sum_apply, ← nabla1_gradCov h hf]
  simp only [Function.comp_apply, Pi.smul_apply, Pi.add_apply, Mat.tp, Mat.mv, conn, nabla1,
    Axes.coord_pi]
  tens_ring

lemma df_cov (hf : CAt 2 f (p t)) (hp : HasDerivWithinAt p v I t)
    {w : ℝ → X n} {a : X n} (hw : CovAt h (p t) v w a I t) :
    HasDerivWithinAt (fun s => fderiv ℝ f (p s) (w s))
      ((hess h f (p t)).bil v (w t) + fderiv ℝ f (p t) a) I t := by
  have hd := (co_cov h hf hp).dot hw
  rw [dotProduct_comm, Mat.dot_tp_mv, ← Mat.bil_eq_dot] at hd
  simpa only [Function.comp_apply, co_dot] using hd

lemma grad_cov (hh : MetricAt 1 h (p t)) (hf : CAt 2 f (p t))
    (hp : HasDerivWithinAt p v I t) :
    CovAt h (p t) v (gradVec h f ∘ p) ((h (p t)).inv.mv ((hess h f (p t)).tp.mv v)) I t :=
  (coAt_iff_covAt hh hp).mp (co_cov h hf hp)

end Path

private lemma line (x v : X n) : ∃ p : ℝ → X n, x = p 0 ∧ HasDerivWithinAt p v univ 0 := by
  refine ⟨fun t => x + t • v, by simp, ?_⟩
  rw [hasDerivWithinAt_univ]
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

lemma hess_bil (hf : CAt 2 f x) (h : X n → Mat n) (v w : X n) :
    (hess h f x).bil v w = fderiv ℝ (fderiv ℝ f) x v w
      - fderiv ℝ f x ((conn h x v).mv w) := by
  obtain ⟨p, rfl, hp⟩ := line x v
  have hw : CovAt h (p 0) v (fun _ => w) ((conn h (p 0) v).mv w) univ 0 := by
    rw [CovAt, sub_self]; exact hasDerivWithinAt_const ..
  have d := (hf.fderiv_c (l := 1) le_rfl).diff1.hasFDerivAt.comp_hasDerivWithinAt 0 hp
  have e := (hasDerivWithinAt_univ.mp (df_cov hf hp hw)).unique
    ((hasDerivWithinAt_univ.mp d).clm_apply (hasDerivAt_const _ w))
  simpa only [map_zero, eq_sub_iff_add_eq, add_zero] using e

lemma fderiv_grad (hh : MetricAt 1 h x) (hf : CAt 2 f x) (v : X n) :
    fderiv ℝ (gradVec h f) x v =
      (h x).inv.mv ((hess h f x).tp.mv v) - (conn h x v).mv (gradVec h f x) := by
  obtain ⟨p, rfl, hp⟩ := line x v
  have d := (c_grad hh hf).diff1.hasFDerivAt.comp_hasDerivWithinAt 0 hp
  exact (hasDerivWithinAt_univ.mp d).unique (hasDerivWithinAt_univ.mp (grad_cov hh hf hp))

lemma fderiv_gradSq (hh : MetricAt 1 h x) (hf : CAt 2 f x) (v : X n) :
    fderiv ℝ (gradSq h f) x v = 2 * (hess h f x).bil v (gradVec h f x) := by
  obtain ⟨p, rfl, hp⟩ := line x v
  have h1 := (c_gradSq hh hf).diff1.hasFDerivAt.comp_hasDerivWithinAt 0 hp
  refine (hasDerivWithinAt_univ.mp h1).unique (hasDerivWithinAt_univ.mp ?_)
  rw [Mat.bil_eq_dot, ← Mat.dot_tp_mv, dotProduct_comm]
  exact (co_cov h hf hp).inv_sq hh hp

/-! ### From conformal to physical metric -/

def physical (h : X n → Mat n) (Ω : X n → ℝ) (x : X n) : Mat n :=
  (Ω x)⁻¹ ^ 2 • h x

variable {Ω : X n → ℝ}

lemma metric_physical (hh : MetricAt k h x) (ho : CAt k Ω x) (ne : Ω x ≠ 0) :
    MetricAt k (physical h Ω) x where
  reg := ((ho.inv ne).pow 2).smul hh.reg
  symm := hh.symm.mono fun _ hy => hy.smul _
  det := (hh.isMetric.smul (pow_ne_zero _ (inv_ne_zero ne))).det

lemma conn_physical (hh : MetricAt 1 h x) (ho : CAt 1 Ω x) (ne : Ω x ≠ 0)
    (v w : X n) :
    (conn (physical h Ω) x v).mv w = (conn h x v).mv w - (Ω x)⁻¹ •
      (fderiv ℝ Ω x v • w + fderiv ℝ Ω x w • v - (h x).bil v w • gradVec h Ω x) := by
  ext i
  unfold physical
  simp only [conn_mv, Mat.bil, christ_conformal hh ho ne, fderiv_eq_sum, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Axes.coord_pi]
  tens_ring

lemma hess_physical (hh : MetricAt 1 h x) (ho : CAt 1 Ω x) (ne : Ω x ≠ 0)
    (hf : CAt 2 f x) (v w : X n) :
    (hess (physical h Ω) f x).bil v w = (hess h f x).bil v w +
      (Ω x)⁻¹ * (fderiv ℝ Ω x v * fderiv ℝ f x w + fderiv ℝ Ω x w * fderiv ℝ f x v -
        (h x).bil v w * fderiv ℝ f x (gradVec h Ω x)) := by
  rw [hess_bil hf, hess_bil hf, conn_physical hh ho ne, map_sub, sub_sub_eq_add_sub,
    add_sub_right_comm]
  simp only [map_smul, map_add, map_sub, smul_eq_mul]

variable {p v : ℝ → X n} {I : Set ℝ} {t : ℝ}

/-- Along physical geodesics, the rescaled velocity has conformal covariant derivative a
multiple of the normal. -/
lemma cov_momentum (hh : MetricAt 1 h (p t)) (ho : CAt 1 Ω (p t)) (ne : Ω (p t) ≠ 0)
    (hp : HasDerivWithinAt p (v t) I t)
    (hv : CovAt (physical h Ω) (p t) (v t) v 0 I t) :
    CovAt h (p t) (v t) (fun s => (Ω (p s))⁻¹ ^ 2 • v s)
      ((-(Ω (p t))⁻¹ ^ 3 * (h (p t)).bil (v t) (v t)) • gradVec h Ω (p t)) I t := by
  have hd := ((ho.diff1.hasFDerivAt.comp_hasDerivWithinAt t hp).inv ne).pow 2
  unfold CovAt at hv ⊢
  rw [conn_physical hh ho ne] at hv
  refine (hd.smul hv).congr_deriv ?_
  rw [Mat.mv_smul]
  simp only [Pi.pow_apply, Pi.inv_apply, Function.comp_apply, div_eq_mul_inv, ← inv_pow]
  module

lemma cov_physical_null (hh : MetricAt 1 h (p t)) (ho : CAt 1 Ω (p t)) (ne : Ω (p t) ≠ 0)
    {a : ℝ} (hp : HasDerivWithinAt p (a • v t) I t)
    (hv : CovAt h (p t) (a • v t) v 0 I t) (hz : (h (p t)).bil (v t) (v t) = 0) :
    CovAt (physical h Ω) (p t) (a • v t) (fun s => (Ω (p s)) ^ 2 • v s) 0 I t := by
  have hd := ho.diff1.hasFDerivAt.comp_hasDerivWithinAt t hp
  unfold CovAt at hv ⊢
  rw [Mat.mv_smul, conn_physical hh ho ne, Mat.bil_smul_left, hz]
  refine ((hd.pow 2).smul hv).congr_deriv ?_
  simp only [Pi.pow_apply, Function.comp_apply]
  have he : Ω (p t) ^ 2 * (Ω (p t))⁻¹ = Ω (p t) := by field_simp
  symm
  rw [smul_sub, smul_smul, he, map_smul, smul_eq_mul, smul_zero]
  module

lemma co_smul (f : X n → ℝ) (a : ℝ) (x : X n) :
    gradCov (a • f) x = a • gradCov f x := by
  ext i
  unfold gradCov
  rw [pd, fderiv_const_smul_field]
  rfl

end Conf
end

/-!
## Far-piece geometry

On the rectangle up to Scri and through the horizon. Conformal factor
`omega = y / scale`. Optical gradient identities and screen Hessian estimates.
-/

section
namespace Far

open Opt Conf

def omega (F : Far) : X 4 → ℝ := F.scale⁻¹ • uncY
def clock (x : X 4) : ℝ := ret x - uncY x

theorem as_physical (F : Far) : F.g = physical F.h F.omega := by
  funext x
  rw [g, Opt.phys, smul_smul, physical, omega, Pi.smul_apply, smul_eq_mul,
    mul_inv, inv_inv, mul_pow]

namespace OK

variable {F : Far} {d : ℝ} (h : F.OK d) {x : X 4}
include h

theorem m_at (hx : x ∈ F.domain d) : MetricAt 1 F.h x := h.reg x hx
theorem optics (hx : x ∈ F.domain d) : Form x (F.h x) := h.optical x hx

theorem c_ret {k} (hx : x ∈ F.domain d) : CAt k ret x :=
  contDiffAt_ret (h.ret_neg hx)
theorem c_clock {k} (hx : x ∈ F.domain d) : CAt k clock x :=
  (h.c_ret hx).sub (contDiffAt_uncY (h.ret_neg hx))
theorem c_omega {k} (hx : x ∈ F.domain d) : CAt k F.omega x :=
  contDiffAt_const.smul (contDiffAt_uncY (h.ret_neg hx))

theorem uncY_pos (hx : x ∈ F.domain d) (ht : x 0 < 0) : 0 < uncY x :=
  div_pos_of_neg_of_neg ht (h.ret_neg hx)
theorem omega_pos (hx : x ∈ F.domain d) (ht : x 0 < 0) : 0 < F.omega x :=
  mul_pos (inv_pos.mpr h.scale_pos) (h.uncY_pos hx ht)

omit h in
theorem omega_zero (F : Far) (ht : x 0 = 0) : F.omega x = 0 := by
  simp [omega, uncY, ht]

theorem metric_g (hx : x ∈ F.domain d) (ht : x 0 < 0) :
    MetricAt 100 F.g x := by
  rw [F.as_physical]
  exact metric_physical
    ⟨h.interior x hx ht, (h.m_at hx).symm, (h.m_at hx).det⟩
    (h.c_omega hx) (h.omega_pos hx ht).ne'

theorem metric_g_one (hx : x ∈ F.domain d) (ht : x 0 < 0) :
    MetricAt 1 F.g x :=
  (h.metric_g hx ht).lower (by decide)

theorem optics_g (hx : x ∈ F.domain d) (ht : x 0 < 0) :
    Form x (F.g x) := by
  rw [F.as_physical]
  exact (h.optics hx).smul (pow_pos (inv_pos.mpr (h.omega_pos hx ht)) _)

theorem future_g (hx : x ∈ F.domain d) (ht : x 0 < 0) (v : X 4) :
    Future (F.g x) dtCov v ↔ Future (F.h x) (τ x) v := by
  rw [F.as_physical, physical, future_smul (pow_pos (inv_pos.mpr (h.omega_pos hx ht)) _)]
  exact ((h.optics hx).oriented.future_iff
    ((h.optics hx).dt_isTime (h.uncY_pos hx ht))).symm

theorem temporal_g (hx : x ∈ F.domain d) (ht : x 0 < 0) : Temporal (F.g x) :=
  (h.optics_g hx ht).temporal (h.uncY_pos hx ht)

end OK

def normal (F : Far) (x : X 4) := gradVec F.h F.omega x

theorem co_omega (F : Far) (x : X 4) : gradCov F.omega x = F.scale⁻¹ • dy x :=
  co_smul ..

theorem normal_eq (F : Far) (x : X 4) : F.normal x = F.scale⁻¹ • N x (F.h x) := by
  rw [normal, gradVec, co_omega, Mat.mv_smul]; rfl

namespace OK

variable {F : Far} {d : ℝ} (h : F.OK d) {x : X 4}
include h

theorem normal_c (hx : x ∈ F.domain d) : CAt 1 F.normal x :=
  c_grad (h.m_at hx) (h.c_omega hx)

theorem normal_light (hx : x ∈ F.domain d) : Lightlike (F.h x) (τ x) (F.normal x) := by
  rw [normal_eq]
  exact (h.optics hx).lightlike_N.smul (inv_pos.mpr h.scale_pos)

theorem normal_bil (hx : x ∈ F.domain d) (v : X 4) :
    (F.h x).bil (F.normal x) v = fderiv ℝ F.omega x v :=
  grad_bil (h.m_at hx) F.omega v

theorem normal_null (hx : x ∈ F.domain d) :
    fderiv ℝ F.omega x (F.normal x) = 0 := by
  rw [← h.normal_bil hx]
  exact (h.normal_light hx).1

theorem omega_nonpos (hx : x ∈ F.domain d) {v : X 4} (hv : Future (F.h x) (τ x) v) :
    fderiv ℝ F.omega x v ≤ 0 := by
  rw [← h.normal_bil hx]
  exact (h.optics hx).oriented.bil_nonpos (h.normal_light hx).future hv

theorem normal_ret (hx : x ∈ F.domain d) :
    fderiv ℝ ret x (F.normal x) = F.scale⁻¹ * (f x (F.h x))⁻¹ := by
  rw [normal_eq, map_smul, fderiv_ret, (h.optics hx).du_N]
  rfl

theorem normal_ret_pos (hx : x ∈ F.domain d) : 0 < fderiv ℝ ret x (F.normal x) := by
  rw [h.normal_ret hx]
  exact mul_pos (inv_pos.mpr h.scale_pos) (inv_pos.mpr (h.optics hx).f_pos)

private theorem kill_grad {u : X 4 → ℝ} (hx : x ∈ F.domain d) (hu : CAt 2 u x)
    (hz : ∀ y ∈ F.domain d, gradSq F.h u y = 0) (v : X 4) :
    (hess F.h u x).bil v (gradVec F.h u x) = 0 := by
  have de := h.thick_domain.fderiv_eq hx (c_gradSq (h.m_at hx) hu)
    (f' := fun _ => 0) contDiffAt_const
    (by filter_upwards [self_mem_nhdsWithin] with y using hz y)
  have hd := fderiv_gradSq (h.m_at hx) hu v
  simpa [de] using hd.symm

theorem omega_flat (hx : x ∈ F.domain d) (ht : x 0 = 0) :
    hess F.h F.omega x = 0 := by
  rw [omega, hess_const_smul, Pi.smul_apply, h.scri x hx ht, smul_zero]

end OK

/-! ### Uniform quadratic bounds -/

private theorem bil_bound {E : Type} [NormedAddCommGroup E]
    {f : X 4 → E} {x} (hf : ContinuousAt f x) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ A : Mat 4, ‖A‖ ≤ ‖f y‖ →
      ∀ v w, ‖A.bil v w‖ ≤ C * ‖v‖ * ‖w‖ := by
  refine ⟨(4 * 4) * (‖f x‖+1), by positivity, ?_⟩
  filter_upwards [hf.norm.eventually (ge_mem_nhds (lt_add_one _))] with y hy A h v w
  apply (A.norm_bil_le ..).trans
  rw [Nat.cast_ofNat, ← mul_assoc, ← mul_assoc]
  gcongr
  exact h.trans hy

namespace OK

variable {F : Far} {d : ℝ} (h : F.OK d) {x : X 4}
include h

theorem conn_bound (hx : x ∈ F.domain d) :
    ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v w, ‖(conn F.h y v).mv w‖ ≤ C * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hp, hq⟩ := bil_bound
    (christ_reg (k := 0) (h.m_at hx).reg (h.m_at hx).det).continuousAt
  refine ⟨C, hp, ?_⟩
  filter_upwards [hq] with y q v w
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [conn_mv]
  exact q _ (norm_le_pi_norm ..) v w

theorem ctau (hx : x ∈ F.domain d) : ContinuousAt τ x :=
  (contDiffAt_τ (k := 0) (h.ret_neg hx)).continuousAt

theorem norm_bound (hx : x ∈ F.domain d) :
    ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v, Future (F.h y) (τ y) v → ‖v‖ ≤ C * (τ y ⬝ᵥ v) := by
  obtain ⟨C, hC, H⟩ := (h.optics hx).oriented.norm_le
  exact ⟨C, hC, ((h.m_at hx).reg.continuousAt.prodMk (h.ctau hx)).eventually H⟩

private theorem screen_bound (hx : x ∈ F.domain d)
    {H : X 4 → Mat 4} (hc : ContinuousAt H x) :
    ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝[F.domain d] x,
      ∀ v, τ y ⬝ᵥ v = 0 → |(H y).bil v v| ≤ C * (F.h y).bil v v := by
  obtain ⟨C, hC, hq⟩ := bil_bound hc
  let T y := -(F.h y).inv.mv (τ y)
  have rg := h.m_at hx
  have ct : ContinuousAt T x := ((rg.reg.matInv rg.det).mv
    (contDiffAt_τ (h.ret_neg hx))).continuousAt.neg
  obtain ⟨B, hB, ho⟩ := (h.optics hx).lorentz.ortho_norm_le (v := T x)
    (h.optics hx).oriented.timelike_dual.1
  refine ⟨C*B, mul_pos hC hB, ?_⟩
  have ho' := (rg.reg.continuousAt.prodMk ct).eventually ho
  filter_upwards [self_mem_nhdsWithin, hq.filter_mono nhdsWithin_le_nhds,
    ho'.filter_mono nhdsWithin_le_nhds] with y hy q g v hv
  rw [mul_assoc]
  apply (q _ le_rfl v v).trans
  rw [mul_assoc, ← sq]
  refine mul_le_mul_of_nonneg_left (g v ?_) hC.le
  change (F.h y).bil v (-_) = 0
  rw [Mat.bil_neg_right, (h.optics hy).oriented.isMetric.bil_inv_mv_right,
    dotProduct_comm, hv, neg_zero]

/-- Hessian bound for optical functions u. Since it kills n = gradVec u, shift
v by a multiple of n into the spacelike τ-kernel before estimating. -/
private theorem screen_shift (hx : x ∈ F.domain d) {u : X 4 → ℝ}
    (hu : ∀ y ∈ F.domain d, CAt 2 u y)
    (null : ∀ y ∈ F.domain d, gradSq F.h u y = 0)
    (ne : ∀ y ∈ F.domain d, gradVec F.h u y ≠ 0) :
    ∃ C > 0, ∀ᶠ y in 𝓝[F.domain d] x, ∀ v,
      |(hess F.h u y).bil v v| ≤ C * ((F.h y).bil v v +
        (2/(τ y ⬝ᵥ gradVec F.h u y)) * ((τ y ⬝ᵥ v) * (-fderiv ℝ u y v))) := by
  have g := h.m_at hx
  obtain ⟨C, hC, hbound⟩ := h.screen_bound hx
    (hess_reg (k := 0) g.reg g.det (hu _ hx)).continuousAt
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hbound] with x hx hb v
  let n := gradVec F.h u x
  have hk : ∀ w, (hess F.h u x).bil w n = 0 := h.kill_grad hx (hu _ hx) null
  have hz : (F.h x).bil n n = 0 := by
    rw [grad_bil (h.m_at hx), ← gradSq_eq, null _ hx]
  have hn : τ x ⬝ᵥ n ≠ 0 := fun e => ((h.optics hx).oriented.pos (ne _ hx) e).ne' hz
  let a := (τ x ⬝ᵥ v)/(τ x ⬝ᵥ n)
  have b := hb (v - a • n) (by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self])
  simp only [Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left, Mat.bil_smul_right,
    hk, hz, smul_zero, sub_zero] at b
  rw [(hess_symm (h.m_at hx) (hu _ hx)).bil n v, hk, smul_zero, sub_zero,
    (h.optics hx).oriented.isMetric.symm.bil v n] at b
  refine b.trans_eq ?_
  rw [grad_bil (h.m_at hx)]
  simp only [a, smul_eq_mul]
  ring

theorem tau_normal_pos (hx : x ∈ F.domain d) : 0 < τ x ⬝ᵥ F.normal x :=
  (h.optics hx).oriented.dot_pos (h.normal_light hx).future (h.normal_light hx).ne

/-- Screen estimates for the arrival argument. -/
theorem optical_bound (hx : x ∈ F.domain d) :
    ∃ C > 0, ∃ B > 0, ∀ᶠ y in 𝓝[F.domain d] x,
      ∀ v, Future (F.h y) (τ y) v →
        |(hess F.h F.omega y).bil v v| ≤ C * ((τ y ⬝ᵥ v) * (-fderiv ℝ F.omega y v)) ∧
        -(F.h y).bil v v ≤ B * ((τ y ⬝ᵥ v) * (-fderiv ℝ F.omega y v)) := by
  obtain ⟨C, hC, hb⟩ := h.screen_shift hx (u := F.omega) (fun _ hy => h.c_omega hy)
    (fun _ hy => (gradSq_eq ..).trans (h.normal_null hy))
    (fun _ hy => (h.normal_light hy).ne)
  have cd : Continuous (fun z : X 4 × X 4 => z.1 ⬝ᵥ z.2) :=
    continuous_fst.dotProduct continuous_snd
  have hc : ContinuousAt (fun y => 2/(τ y ⬝ᵥ F.normal y)) x :=
    continuousAt_const.div (cd.continuousAt.comp (f := fun y => (τ y, F.normal y))
      ((h.ctau hx).prodMk (h.normal_c hx).continuousAt))
      (h.tau_normal_pos hx).ne'
  obtain ⟨B, hB⟩ := exists_gt (2/(τ x ⬝ᵥ F.normal x))
  have hp := (div_pos zero_lt_two (h.tau_normal_pos hx)).trans hB
  refine ⟨C*B, mul_pos hC hp, B, hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hb, hc.continuousWithinAt.eventually (ge_mem_nhds hB)]
    with y hy b b' v hv
  have h0 := b v
  have h1 := mul_le_mul_of_nonneg_right b'
    (mul_nonneg hv.2 (neg_nonneg.mpr (h.omega_nonpos hy hv)))
  constructor
  · rw [mul_assoc]
    exact h0.trans (mul_le_mul_of_nonneg_left ((add_le_of_nonpos_left hv.1).trans h1) hC.le)
  · have p := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h0) hC
    exact (neg_le_iff_add_nonneg'.mpr p).trans h1

/-- Near any point of Scri, physical retarded-time Hessian is negative on
spacelike tangents to outgoing leaves. -/
theorem expansion (hx : x ∈ F.domain d) (ht : x 0 = 0) :
    ∀ᶠ y in 𝓝[F.domain d] x, y 0 < 0 →
      ∀ v, fderiv ℝ ret y v = 0 → 0 < (F.g y).bil v v → (hess F.g ret y).bil v v < 0 := by
  obtain ⟨C, _, hb⟩ := h.screen_shift hx (u := ret) (fun _ hy => h.c_ret hy)
    (fun _ hy => (h.optics hy).du_null)
    (fun _ hy eq => by
      have p := h.normal_ret_pos hy
      rw [← grad_bil (h.m_at hy), eq, Mat.bil_zero_left] at p
      exact lt_irrefl _ p)
  have hc := continuousAt_const (y := C) |>.mul (h.c_omega (k := 0) hx).continuousAt
  have hr := ((h.c_ret (k := 1) hx).fderiv_c (l := 0) le_rfl).continuousAt.clm_apply
    (h.normal_c hx).continuousAt
  have he := (hc.continuousWithinAt (s := F.domain d)).eventually_lt hr.continuousWithinAt
    (by simpa [omega_zero F ht] using h.normal_ret_pos hx)
  filter_upwards [self_mem_nhdsWithin, hb, he] with y hy b e yt v hv hv'
  have hp := h.omega_pos hy yt
  rw [F.as_physical, physical, Mat.smul_bil, smul_eq_mul] at hv'
  have hm := pos_of_mul_pos_right hv' (sq_nonneg _)
  have hs := b v
  rw [hv, neg_zero, mul_zero, mul_zero, add_zero] at hs
  rw [F.as_physical, hess_physical (h.m_at hy) (h.c_omega hy) hp.ne' (h.c_ret hy),
    hv, mul_zero, add_zero, zero_sub, mul_neg, ← sub_eq_add_neg, sub_neg]
  refine lt_of_le_of_lt (le_of_abs_le hs) ?_
  rw [mul_left_comm, mul_comm C]
  exact mul_lt_mul_of_pos_left ((lt_inv_mul_iff₀ hp).mpr (by rwa [mul_comm])) hm

end OK
end Far
end

/-!
## Geodesic arrivals at Scri (V.R2.2)

Along a physical causal geodesic with tangent v set `A=Ω⁻²v`, `q=-dΩ(A)`.
Since Ω is optical the conformal transport equation gives
`q'=-Hess_h Ω(v,A)`. The screen estimate implies
`|q'| ≤ C T' q` with T conformal temporal and finite at arrival.
So q stays finite and nondegenerate, and `(1/Ω)'=q` yields completeness.
Also `-g(v,v) ≤ C T' q` forces nullness since T stays bounded.
Thus A is conformally parallel, hence has a limit; the result for q gives
transversality.
-/

namespace Far

/-! ### End estimates -/

namespace Tail

variable {I : Set ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : ℝ → E} {T : ℝ → ℝ}

private theorem increments {f g : ℝ → ℝ} {x y} (le : x ≤ y) (sub : Icc x y ⊆ I)
    (d : ∀ t ∈ Icc x y, ∃ a b, HasDerivWithinAt f a I t ∧ HasDerivWithinAt g b I t ∧ a ≤ b) :
    f y - f x ≤ g y - g x := by
  choose! a b hf hg h using d
  have hd := fun t ht => ((hg t ht).sub (hf t ht)).mono sub
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => sub_nonneg.mpr (h t (interior_subset ht)))
  have h : g x - f x ≤ g y - f y := m (left_mem_Icc.mpr le) (right_mem_Icc.mpr le) le
  linarith only [h]

/-- On a tail with T-oscillation at most 1/2 and ‖z'‖ ≤ T' ‖z‖,
any one value z(c) controls all increments. -/
private theorem step {K : Set ℝ} (o : K.OrdConnected) (sub : K ⊆ I)
    (hs : ∀ a ∈ K, ∀ b ∈ K, dist (T a) (T b) ≤ 1/2)
    (hd : ∀ t ∈ K, ∃ v r, HasDerivWithinAt z v I t ∧ HasDerivWithinAt T r I t ∧
      0 ≤ r ∧ ‖v‖ ≤ r * ‖z t‖)
    {a b c} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    dist (z a) (z b) ≤ dist (T a) (T b) * (2 * ‖z c‖) := by
  have raw {x y M} (hx : x ∈ K) (hy : y ∈ K) (hm : ∀ t ∈ uIcc x y, ‖z t‖ ≤ M) :
      dist (z y) (z x) ≤ dist (T y) (T x) * M := by
    wlog le : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm (T y)]
      exact this hy hx (by rwa [uIcc_comm]) (le_of_not_ge le)
    obtain ⟨f, nf, eq⟩ := exists_dual_vector'' ℝ (z y - z x)
    change f _ = ‖_‖ at eq
    have mp := (norm_nonneg _).trans (hm x left_mem_uIcc)
    rw [dist_eq_norm, ← eq, map_sub, Real.dist_eq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) mp)
    rw [sub_mul]
    have ss := o.out hx hy
    refine increments (f := f ∘ z) (g := fun t => T t * M) le (ss.trans sub) ?_
    intro t ht
    obtain ⟨v, r, dz, dT, nr, bound⟩ := hd t (ss ht)
    refine ⟨_, _, f.hasFDerivAt.comp_hasDerivWithinAt t dz, dT.mul_const _, ?_⟩
    calc
      f v ≤ ‖v‖ := le_of_abs_le (by simpa using f.le_of_opNorm_le nf v)
      _ ≤ _ := bound.trans (mul_le_mul_of_nonneg_left (hm t (Icc_subset_uIcc ht)) nr)
  -- Hence enough to bound ‖z‖ at t. Take the maximum point m
  -- between c and t and apply the raw estimate between c and m.
  apply raw hb ha
  intro t ht
  have s := o.uIcc_subset hc (o.uIcc_subset hb ha ht)
  have cz : ContinuousOn z K := fun u hu => by
    obtain ⟨_, _, p, _⟩ := hd u hu
    exact (p.mono sub).continuousWithinAt
  obtain ⟨m, jm, hm⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc (cz.norm.mono s)
  have h := raw hc (s jm) (fun _ hu => hm (uIcc_subset_uIcc left_mem_uIcc jm hu))
  have h := h.trans (mul_le_mul_of_nonneg_right (hs m (s jm) c hc) (norm_nonneg _))
  rw [dist_eq_norm] at h
  exact (hm right_mem_uIcc).trans (by linarith only [(norm_sub_norm_le _ _).trans h])

/-- A logarithmic derivative estimate on the tail. -/
private theorem limit [CompleteSpace E] (hn : I.Nonempty) (ho : I.OrdConnected)
    {c : ℝ} (hc : Tendsto T (topOf I) (𝓝 c))
    (hd : ∀ᶠ t in topOf I, ∃ v r, HasDerivWithinAt z v I t ∧ HasDerivWithinAt T r I t ∧
      0 ≤ r ∧ ‖v‖ ≤ r * ‖z t‖) :
    ∃ p, Tendsto z (topOf I) (𝓝 p) ∧ (p = 0 → ∀ᶠ t in topOf I, z t = 0) := by
  have := topOf_neBot hn
  obtain ⟨s, hs, small⟩ := (Metric.cauchy_iff.mp hc.cauchy_map).2 (1/2) (by norm_num)
  have hs' : ∀ᶠ t in topOf I, T t ∈ s := hs
  obtain ⟨a, ha, h⟩ := (eventually_topOf hn).mp (hs'.and hd)
  let J := I ∩ Ici a
  have e : ∀ᶠ t in topOf I, t ∈ J := inter_mem self_mem_topOf (eventually_ge_topOf ha)
  have bound {i j k} (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) :=
    step (z := z) (T := T) (ho.inter ordConnected_Ici) inter_subset_left
      (fun _ p _ q => (small _ (h _ p.1 p.2).1 _ (h _ q.1 q.2).1).le)
      (fun _ p => (h _ p.1 p.2).2)
      hi hj hk
  have cauchy : Cauchy (map z (topOf I)) := by
    rw [cauchy_map_iff, tendsto_uniformity_iff_dist_tendsto_zero]
    refine ⟨inferInstance, squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((e.prod_mk e).mono fun x hx => bound hx.1 hx.2 ⟨ha, self_mem_Ici⟩) ?_⟩
    simpa using ((hc.comp tendsto_fst).dist (hc.comp tendsto_snd)).mul_const (2 * ‖z a‖)
  obtain ⟨p, (l : Tendsto z (topOf I) (𝓝 _))⟩ := cauchy_iff_exists_le_nhds.mp cauchy
  refine ⟨p, l, ?_⟩
  rintro rfl
  filter_upwards [e] with i hi
  have d := le_of_tendsto_of_tendsto (tendsto_const_nhds.dist l)
    ((tendsto_const_nhds.dist hc).mul (l.norm.const_mul _))
    (e.mono fun _ hj => bound hi hj hj)
  simpa using d

private theorem leads (hn : I.Nonempty) (ho : I.OrdConnected)
    {f g : ℝ → ℝ} (hf : Tendsto f (topOf I) atTop)
    (h : ∀ᶠ t in topOf I, ∃ a b, HasDerivWithinAt f a I t ∧ HasDerivWithinAt g b I t ∧ a ≤ b) :
    Tendsto g (topOf I) atTop := by
  obtain ⟨a, ha, h⟩ := (eventually_topOf hn).mp h
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (g a - f a) hf)
  filter_upwards [self_mem_topOf, eventually_ge_topOf ha] with t ht le
  have sub := ho.out ha ht
  have inc := increments le sub (fun _ hr => h _ (sub hr) hr.1)
  linarith only [inc]

end Tail

open Opt Conf

/-- A future causal geodesic arriving at Scri. -/
structure Arrival (F : Far) (d : ℝ) where
  ok : F.OK d
  I : Set ℝ
  nonempty : I.Nonempty
  ord : I.OrdConnected
  x : ℝ → X 4
  v : ℝ → X 4
  geo : Coord.Geodesic F.g x v I
  maps : MapsTo x I {z ∈ F.domain d | z 0 < 0}
  future : ∀ t ∈ I, Future (F.g (x t)) dtCov (v t)
  p : X 4
  end_zero : p 0 = 0
  arrives : Tendsto x (topOf I) (𝓝 p)

namespace Arrival

variable {F : Far} {d : ℝ} (r : Arrival F d) {t : ℝ}

lemma dom (ht : t ∈ r.I) : r.x t ∈ F.domain d := (r.maps ht).1
lemma neg (ht : t ∈ r.I) : r.x t 0 < 0 := (r.maps ht).2

lemma limit_within : Tendsto r.x (topOf r.I) (𝓝[F.domain d] r.p) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨r.arrives, by filter_upwards [self_mem_topOf] with _ using r.dom⟩

lemma end_dom : r.p ∈ F.domain d := by
  have := topOf_neBot r.nonempty
  exact (F.closed_domain d).mem_of_tendsto r.arrives (r.limit_within self_mem_nhdsWithin)

def w (t : ℝ) := (F.omega (r.x t))⁻¹
def A (t : ℝ) := r.w t ^ 2 • r.v t
def q (t : ℝ) := -fderiv ℝ F.omega (r.x t) (r.A t)
def T (t : ℝ) := clock (r.x t)
def speed (t : ℝ) := τ (r.x t) ⬝ᵥ r.v t

lemma pos (ht : t ∈ r.I) : 0 < F.omega (r.x t) :=
  r.ok.omega_pos (r.dom ht) (r.neg ht)

lemma future_h (ht : t ∈ r.I) : Future (F.h (r.x t)) (τ (r.x t)) (r.v t) :=
  (r.ok.future_g (r.dom ht) (r.neg ht) _).mp (r.future _ ht)

lemma speed_nn (ht : t ∈ r.I) : 0 ≤ r.speed t :=
  (r.future_h ht).2

lemma A_future (ht : t ∈ r.I) : Future (F.h (r.x t)) (τ (r.x t)) (r.A t) :=
  (r.future_h ht).smul (sq_nonneg _)

lemma q_nn (ht : t ∈ r.I) : 0 ≤ r.q t :=
  neg_nonneg.mpr (r.ok.omega_nonpos (r.dom ht) (r.A_future ht))

lemma T_lim : Tendsto r.T (topOf r.I) (𝓝 (clock r.p)) :=
  (r.ok.c_clock (k := 0) r.end_dom).continuousAt.tendsto.comp r.arrives

lemma T_deriv (ht : t ∈ r.I) : HasDerivWithinAt r.T (r.speed t) r.I t :=
  ((r.ok.c_clock (r.dom ht)).diff1.hasFDerivAt.comp_hasDerivWithinAt t (r.geo.deriv t ht))
    |>.congr_deriv (r.ok.fderiv_tempo (r.dom ht) _)

lemma w_lim : Tendsto r.w (topOf r.I) atTop := by
  have c := (r.ok.c_omega (k := 0) r.end_dom).continuousAt.tendsto.comp r.arrives
  rw [OK.omega_zero F r.end_zero] at c
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨c, by filter_upwards [self_mem_topOf] with _ ht using r.pos ht⟩)

lemma w_deriv (ht : t ∈ r.I) : HasDerivWithinAt r.w (r.q t) r.I t := by
  have c := (r.ok.c_omega (r.dom ht)).diff1.hasFDerivAt
  refine ((c.comp_hasDerivWithinAt t (r.geo.deriv t ht)).inv (r.pos ht).ne').congr_deriv ?_
  rw [q, A, map_smul, smul_eq_mul, w, inv_pow]
  simp only [Function.comp_apply, div_eq_mul_inv]; ring

lemma A_cov (ht : t ∈ r.I) :
    Coord.CovAt F.h (r.x t) (r.v t) r.A
      ((-(r.w t)^3 * (F.h (r.x t)).bil (r.v t) (r.v t)) • F.normal (r.x t)) r.I t :=
  cov_momentum (r.ok.m_at (r.dom ht)) (r.ok.c_omega (r.dom ht)) (r.pos ht).ne'
    (r.geo.deriv t ht) (by rw [← F.as_physical]; exact r.geo.parallel t ht)

lemma q_deriv (ht : t ∈ r.I) :
    HasDerivWithinAt r.q (-(hess F.h F.omega (r.x t)).bil (r.v t) (r.A t)) r.I t := by
  have h := df_cov (r.ok.c_omega (r.dom ht)) (r.geo.deriv t ht) (r.A_cov ht)
  rw [map_smul, r.ok.normal_null (r.dom ht), smul_zero, add_zero] at h
  exact h.neg

lemma q_lim : ∃ z > 0, Tendsto r.q (topOf r.I) (𝓝 z) := by
  have := topOf_neBot r.nonempty
  obtain ⟨C, hC, _, _, hb⟩ := r.ok.optical_bound r.end_dom
  obtain ⟨z, hz, he⟩ := Tail.limit (z := r.q) r.nonempty r.ord (r.T_lim.const_mul C)
    (by
      filter_upwards [self_mem_topOf, r.limit_within.eventually hb] with t ht h
      refine ⟨_, _, r.q_deriv ht, (r.T_deriv ht).const_mul _, mul_nonneg hC.le (r.speed_nn ht), ?_⟩
      rw [Real.norm_of_nonneg (r.q_nn ht), norm_neg, q, A, Mat.bil_smul_right, map_smul,
        smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (h _ (r.future_h ht)).1 (sq_nonneg _)
        _ = _ := by unfold speed; ring)
  have hnn : 0 ≤ z := ge_of_tendsto hz (by
    filter_upwards [self_mem_topOf] with _ using r.q_nn)
  refine ⟨z, hnn.lt_of_ne ?_, hz⟩
  rintro rfl
  have bad : Tendsto (fun _ => (0 : ℝ)) (topOf r.I) atTop := by
    apply Tail.leads r.nonempty r.ord r.w_lim
    filter_upwards [self_mem_topOf, he rfl] with _ ht h
    exact ⟨_, _, r.w_deriv ht, hasDerivWithinAt_const .., h.le⟩
  exact (not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds) bad

lemma q_bounded : ∃ L > 0, ∀ᶠ t in topOf r.I, r.q t ≤ L := by
  obtain ⟨z, zpos, hz⟩ := r.q_lim
  obtain ⟨L, hL⟩ := exists_gt z
  exact ⟨L, zpos.trans hL, hz.eventually (ge_mem_nhds hL)⟩

lemma complete : ¬ BddAbove r.I := by
  rintro ⟨b, hb⟩
  obtain ⟨L, pos, hL⟩ := r.q_bounded
  have h : Tendsto (fun t => L*t) (topOf r.I) atTop := by
    apply Tail.leads r.nonempty r.ord r.w_lim
    filter_upwards [self_mem_topOf, hL] with _ ht h
    exact ⟨_, _, r.w_deriv ht, (hasDerivWithinAt_id ..).const_mul L,
      by simpa only [mul_one] using h⟩
  have := topOf_neBot r.nonempty
  obtain ⟨t, ht, hg⟩ := (eventually_mem_set.mpr self_mem_topOf |>.and
    (h.eventually (eventually_gt_atTop (L*b)))).exists
  exact (mul_le_mul_of_nonneg_left (hb ht) pos.le).not_gt hg

lemma g_reg : ∀ t ∈ r.I, MetricAt 1 F.g (r.x t) :=
  fun _ ht => r.ok.metric_g_one (r.dom ht) (r.neg ht)

lemma v_ne (ht : t ∈ r.I) : r.v t ≠ 0 := by
  obtain ⟨z, zpos, hz⟩ := r.q_lim
  have := topOf_neBot r.nonempty
  obtain ⟨s, hq, hs⟩ := ((hz.eventually (lt_mem_nhds zpos)).and self_mem_topOf).exists
  exact r.geo.parallel.ne_zero r.g_reg r.geo.continuousOn r.geo.continuousOn_vel r.ord hs ht
    (fun hv => hq.ne' (by rw [q, A, hv, smul_zero, map_zero, neg_zero]))

lemma null (ht : t ∈ r.I) :
    (F.g (r.x t)).bil (r.v t) (r.v t) = 0 := by
  by_contra ne
  let m := -(F.g (r.x t)).bil (r.v t) (r.v t)
  have hp : 0 < m := neg_pos.mpr ((r.future _ ht).1.lt_of_ne ne)
  obtain ⟨_, _, B, hB, h⟩ := r.ok.optical_bound r.end_dom
  obtain ⟨L, _, hL⟩ := r.q_bounded
  have := topOf_neBot r.nonempty
  apply not_tendsto_atTop_of_tendsto_nhds (r.T_lim.const_mul (B*L))
  have htend : Tendsto (fun s => m*s) (topOf r.I) atTop := by
    rw [topOf_atTop r.ord r.complete]
    exact tendsto_id.const_mul_atTop hp
  apply Tail.leads r.nonempty r.ord htend
  filter_upwards [self_mem_topOf, r.limit_within.eventually h, hL] with s hs b qle
  refine ⟨_, _, (hasDerivWithinAt_id ..).const_mul m, (r.T_deriv hs).const_mul _, ?_⟩
  rw [mul_one]
  calc
    m = -(F.g (r.x s)).bil (r.v s) (r.v s) := by rw [r.geo.bil r.g_reg r.ord ht hs]
    _ ≤ B * r.q s * r.speed s := by
      rw [F.as_physical, physical, Mat.smul_bil, smul_eq_mul, ← mul_neg]
      refine (mul_le_mul_of_nonneg_left (b _ (r.future_h hs)).2 (sq_nonneg _)).trans_eq ?_
      rw [q, A, map_smul, smul_eq_mul, w, speed]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left qle hB.le) (r.speed_nn hs)

lemma lightlike (t : ℝ) (ht : t ∈ r.I) :
    Lightlike (F.g (r.x t)) dtCov (r.v t) :=
  ⟨r.null ht, (r.ok.temporal_g (r.dom ht) (r.neg ht)).dot_pos (r.future t ht) (r.v_ne ht)⟩

lemma null_h (ht : t ∈ r.I) :
    (F.h (r.x t)).bil (r.v t) (r.v t) = 0 := by
  have h := r.null ht
  rw [F.as_physical, physical, Mat.smul_bil, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero (r.pos ht).ne'))

lemma A_null (ht : t ∈ r.I) :
    (F.h (r.x t)).bil (r.A t) (r.A t) = 0 := by
  rw [A, Mat.bil_smul_left, Mat.bil_smul_right, r.null_h ht, smul_zero, smul_zero]

lemma A_lim : ∃ u, Tendsto r.A (topOf r.I) (𝓝 u) := by
  obtain ⟨C, hC, hc⟩ := r.ok.conn_bound r.end_dom
  obtain ⟨B, hB, hb⟩ := r.ok.norm_bound r.end_dom
  refine (Tail.limit (z := r.A) r.nonempty r.ord (r.T_lim.const_mul (C*B)) ?_).imp
    (fun _ => And.left)
  filter_upwards [self_mem_topOf, r.arrives.eventually hc, r.arrives.eventually hb]
    with t ht c b
  have h := r.A_cov ht
  rw [r.null_h ht, mul_zero, zero_smul, Coord.CovAt, zero_sub] at h
  refine ⟨_, _, h, (r.T_deriv ht).const_mul _,
    mul_nonneg (mul_nonneg hC.le hB.le) (r.speed_nn ht), ?_⟩
  rw [norm_neg, mul_assoc C]
  exact (c ..).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (b _ (r.future_h ht)) hC.le) (norm_nonneg _))

lemma transverse : ∃ u, Tendsto r.A (topOf r.I) (𝓝 u) ∧
    Lightlike (F.h r.p) (τ r.p) u ∧ fderiv ℝ F.omega r.p u < 0 := by
  obtain ⟨u, hu⟩ := r.A_lim
  have := topOf_neBot r.nonempty
  obtain ⟨z, zpos, hz⟩ := r.q_lim
  have hc := ((r.ok.c_omega (k := 1) r.end_dom).fderiv_c (l := 0)
    le_rfl).continuousAt.tendsto.comp r.arrives
  have hcu := (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hc.prodMk_nhds hu)
  have he : z = -fderiv ℝ F.omega r.p u := tendsto_nhds_unique hz hcu.neg
  rw [gt_iff_lt, he, neg_pos] at zpos
  refine ⟨u, hu, ?_, zpos⟩
  have ne : u ≠ 0 := fun h => zpos.ne (by rw [h, map_zero])
  have hg := (r.ok.m_at r.end_dom).reg.continuousAt.tendsto.comp r.arrives
  have fut := future_of_tendsto hg ((r.ok.ctau r.end_dom).tendsto.comp r.arrives) hu
    (by filter_upwards [self_mem_topOf] with _ using r.A_future)
  refine ⟨?_, (r.ok.optics r.end_dom).oriented.dot_pos fut ne⟩
  have hb := (Mat.smooth_bil (d := 4) (e := 4)).continuous.continuousAt.tendsto.comp
    (hg.prodMk_nhds (hu.prodMk_nhds hu))
  exact isClosed_singleton.mem_of_tendsto hb
    (by filter_upwards [self_mem_topOf] with _ using r.A_null)

end Arrival
end Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
