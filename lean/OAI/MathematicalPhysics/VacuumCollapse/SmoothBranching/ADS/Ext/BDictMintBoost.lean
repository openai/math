module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardWing

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.PoseChart.OFocusChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Boost rules at a point

The ADS bchirp Penrose calculation. Here a frame is a Jacobian and a scale.
Defines the associated linear transformations of metrics, volume elements,
densities of upper two-tensors (in particular, the Euler–Einstein density),
and vector densities.

Use the absolute Jacobian. Thus, in particular, volume elements preserve
positive root conventions. By dimension four and the choice of scales,
the density operation is a pure coordinate change.

These formulas do not depend on having an actual change of variables.
Regard all coordinates as real in the zoom, but allow complex tensors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

namespace Boost

/-- Parameters at a boosted point: dilation parameter and Jacobian
(columns are the frame vectors including their scaling). -/
structure Frame where
  α : K
  J : Wing.M4

namespace Frame

variable (f : Frame)

/-- Complex frame. -/
def j : KM := f.J.map (algebraMap K KC)

/-- Absolute Jacobian. -/
def fee : KC := ↑|f.J.det|

/-- Volume element for the boosted metric. -/
def volume (m : KC) : KC := (f.α ^ 4 : KC)⁻¹ * f.fee * m

/-- Cosmological constant for the boosted metric. -/
def cosmo (Λ : KC) : KC := f.α ^ 2 * Λ

/-- Metric pull and scale. -/
def metric : KM →ₗ[KC] KM where
  toFun h := (f.α ^ 2 : KC)⁻¹ • (f.jᵀ * h * f.j)
  map_add' x y := by rw [mul_add, add_mul, smul_add]
  map_smul' c h := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

/-- Upper two-tensor density pull. -/
def charge : KM →ₗ[KC] KM where
  toFun T := f.fee • (f.j⁻¹ * T * (f.j⁻¹)ᵀ)
  map_add' x y := by rw [mul_add, add_mul, smul_add]
  map_smul' c T := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

/-- Upper vector density pull, e.g. for the covariant divergence. -/
def burden : (Fin 4 → KC) →ₗ[KC] (Fin 4 → KC) where
  toFun v := f.fee • (f.j⁻¹ *ᵥ v)
  map_add' x y := by rw [Matrix.mulVec_add, smul_add]
  map_smul' c v := by rw [Matrix.mulVec_smul, smul_comm]; rfl

theorem metric_apply (h : KM) :
    f.metric h = (f.α ^ 2 : KC)⁻¹ • (f.jᵀ * h * f.j) := rfl

theorem charge_apply (T : KM) :
    f.charge T = f.fee • (f.j⁻¹ * T * (f.j⁻¹)ᵀ) := rfl

theorem burden_apply (v : Fin 4 → KC) :
    f.burden v = f.fee • (f.j⁻¹ *ᵥ v) := rfl

/-- Inverse metric transformation (for valid frames). -/
def unmetric : KM →ₗ[KC] KM where
  toFun h := (f.α ^ 2 : KC) • ((f.j⁻¹)ᵀ * h * f.j⁻¹)
  map_add' x y := by rw [mul_add, add_mul, smul_add]
  map_smul' c h := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

/-- Push from the boost. -/
def refund : KM →ₗ[KC] KM where
  toFun T := f.fee⁻¹ • (f.j * T * f.jᵀ)
  map_add' x y := by rw [mul_add, add_mul, smul_add]
  map_smul' c T := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

theorem unmetric_apply (h : KM) :
    f.unmetric h = (f.α ^ 2 : KC) • ((f.j⁻¹)ᵀ * h * f.j⁻¹) := rfl

theorem refund_apply (T : KM) :
    f.refund T = f.fee⁻¹ • (f.j * T * f.jᵀ) := rfl

theorem det_j : f.j.det = (f.J.det : KC) :=
  ((algebraMap K KC).map_det f.J).symm

theorem j_inv : f.j⁻¹ = (f.J⁻¹).map (algebraMap K KC) := by
  let φ := algebraMap K KC
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  have e : f.j.adjugate = f.J.adjugate.map φ := (φ.map_adjugate f.J).symm
  have d : f.j.det = φ f.J.det := f.det_j
  rw [e, d]
  ext i j : 1
  change (φ _)⁻¹ * φ _ = φ (_ * _)
  rw [map_mul, map_inv₀]

theorem metric_symm {h : KM} (hh : h.IsSymm) : (f.metric h).IsSymm := by
  rw [metric_apply, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hh, mul_assoc]

theorem unmetric_symm {h : KM} (hh : h.IsSymm) : (f.unmetric h).IsSymm := by
  rw [unmetric_apply, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hh, mul_assoc]

theorem charge_symm {h : KM} (hh : h.IsSymm) : (f.charge h).IsSymm := by
  rw [charge_apply, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hh, mul_assoc]

theorem refund_symm {h : KM} (hh : h.IsSymm) : (f.refund h).IsSymm := by
  rw [refund_apply, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hh, mul_assoc]

theorem fee_sq : f.fee ^ 2 = f.j.det ^ 2 := by
  rw [fee, f.det_j]
  change ((algebraMap K KC) _) ^ 2 = ((algebraMap K KC) _) ^ 2
  rw [← map_pow, ← map_pow, sq_abs]

theorem volume_sq {g : KM} {μ : KC} (hμ : μ ^ 2 = -g.det) :
    f.volume μ ^ 2 = -(f.metric g).det := by
  rw [volume, metric_apply, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, mul_pow, mul_pow, hμ, f.fee_sq, Fintype.card_fin,
      inv_pow, inv_pow, ← pow_mul, ← pow_mul]
  ring

structure Valid : Prop where
  ne : f.α ≠ 0
  det : f.J.det ≠ 0

namespace Valid

variable {f} (hf : f.Valid)
include hf

theorem α_ne : (f.α : KC) ≠ 0 :=
  (map_ne_zero (algebraMap K KC)).mpr hf.ne

theorem fee_ne : f.fee ≠ 0 :=
  (map_ne_zero (algebraMap K KC)).mpr <| abs_ne_zero.mpr hf.det

theorem isUnit : IsUnit f.j.det :=
  f.det_j.symm ▸ isUnit_iff_ne_zero.mpr ((map_ne_zero (algebraMap K KC)).mpr hf.det)

theorem left : f.j⁻¹ * f.j = 1 :=
  Matrix.nonsing_inv_mul _ hf.isUnit

theorem right : f.j * f.j⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ hf.isUnit

omit hf in
theorem sandwich {a b c d h : KM} (hx : a * b = 1) (hy : c * d = 1) :
    a * (b * h * c) * d = h := by
  rw [← mul_assoc a, ← mul_assoc a, hx, one_mul, mul_assoc, hy, mul_one]

theorem left_t : (f.j⁻¹)ᵀ * f.jᵀ = 1 := by
  rw [← Matrix.transpose_mul, hf.right, Matrix.transpose_one]

theorem right_t : f.jᵀ * (f.j⁻¹)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, hf.left, Matrix.transpose_one]

theorem unmetric_metric (h : KM) : f.unmetric (f.metric h) = h := by
  rw [unmetric_apply, metric_apply, Matrix.mul_smul, Matrix.smul_mul,
      sandwich hf.left_t hf.right, smul_inv_smul₀ (pow_ne_zero _ hf.α_ne)]

theorem metric_unmetric (h : KM) : f.metric (f.unmetric h) = h := by
  rw [metric_apply, unmetric_apply, Matrix.mul_smul, Matrix.smul_mul,
      sandwich hf.right_t hf.left, inv_smul_smul₀ (pow_ne_zero _ hf.α_ne)]

theorem refund_charge (T : KM) : f.refund (f.charge T) = T := by
  rw [refund_apply, charge_apply, Matrix.mul_smul, Matrix.smul_mul,
      sandwich hf.right hf.left_t, inv_smul_smul₀ hf.fee_ne]

theorem charge_refund (T : KM) : f.charge (f.refund T) = T := by
  rw [charge_apply, refund_apply, Matrix.mul_smul, Matrix.smul_mul,
      sandwich hf.left hf.right_t, smul_inv_smul₀ hf.fee_ne]

theorem push_charge (T : KM) : f.j * f.charge T * f.jᵀ = f.fee • T := by
  rw [charge_apply, Matrix.mul_smul, Matrix.smul_mul, sandwich hf.right hf.left_t]

theorem charge_eq {T S : KM} (h : f.j * S * f.jᵀ = f.fee • T) :
    f.charge T = S := by
  have e : f.refund S = T := by rw [refund_apply, h, inv_smul_smul₀ hf.fee_ne]
  rw [← e, hf.charge_refund]

end Valid

/-- Coarse bounds in terms of the whole boost cost. -/
structure Fit (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  α : ExactPrice b f.α
  jac : Price (-3*b) f.J
  inv : Price (-3*b) (f.J)⁻¹
  det : Price (-5*b) f.J.det
  low : Low (5*b) f.J.det

namespace Fit

variable {f} {b p : ℝ} (hf : f.Fit b)
include hf

theorem valid : f.Valid := ⟨hf.α.low.ne_zero, hf.low.ne_zero⟩

theorem fee : Price (-5*b) f.fee := hf.det.abs.ofK
theorem fee_low : Low (5*b) f.fee := hf.low.abs.ofK

theorem j : Price (-3*b) f.j :=
  price_matrix_iff.mpr fun i k => (hf.jac.entry i k).ofK

theorem j_inv : Price (-3*b) f.j⁻¹ := by
  rw [f.j_inv]
  exact price_matrix_iff.mpr fun i k => (hf.inv.entry i k).ofK

theorem j_t : Price (-3*b) f.jᵀ :=
  price_matrix_iff.mpr fun i k => hf.j.entry k i

theorem j_inv_t : Price (-3*b) (f.j⁻¹)ᵀ :=
  price_matrix_iff.mpr fun i k => hf.j_inv.entry k i

theorem metric {h : KM} (hp : Price p h) : Price (p-12*b) (f.metric h) :=
  (((hf.α.ofK.pow 2).low.inv).smul ((hf.j_t.matMul hp).matMul hf.j)).mono
    (by push_cast; linarith only [hf.nonneg])

theorem unmetric {h : KM} (hp : Price p h) : Price (p-12*b) (f.unmetric h) :=
  ((hf.α.ofK.pow 2).price.smul ((hf.j_inv_t.matMul hp).matMul hf.j_inv)).mono
    (by push_cast; linarith only [hf.nonneg])

theorem volume {m : KC} (hp : Price p m) : Price (p-12*b) (f.volume m) :=
  (((hf.α.ofK.pow 4).low.inv.mul hf.fee).mul hp).mono
    (by push_cast; linarith only [hf.nonneg])

theorem charge {T : KM} (hp : Price p T) : Price (p-12*b) (f.charge T) :=
  (hf.fee.smul ((hf.j_inv.matMul hp).matMul hf.j_inv_t)).mono
    (by linarith only [hf.nonneg])

theorem burden {v : Fin 4 → KC} (hp : Price p v) : Price (p-12*b) (f.burden v) :=
  (hf.fee.smul (hf.j_inv.mulVec hp)).mono (by linarith only [hf.nonneg])

theorem refund {T : KM} (hp : Price p T) : Price (p-12*b) (f.refund T) :=
  (hf.fee_low.inv.smul ((hf.j.matMul hp).matMul hf.j_t)).mono
    (by linarith only [hf.nonneg])

end Fit
end Frame
end Boost

/-! ## Pose boost -/
open DSL Wing Stave

/-- Boost in the stave, based at an offset and launch,
evaluated on its axis at a ruling time. -/
def Wing.boostFrame (f : Wing K) (β z : K) (a : Coord K) : Boost.Frame :=
  ⟨β, f.frame 0 z a * PoseChart.boost β⟩

namespace PoseChart

/-- Boost evaluated at a general position in the chamber. -/
def boostFrame (c : PoseChart) (y : K4) : Boost.Frame :=
  ⟨c.β, c.jac y⟩

theorem boostFrame_wing (c : PoseChart) (y : K4) :
    c.boostFrame y = c.f.boostFrame c.β (c.Z y) (c.a y) := rfl

theorem boostFrame_axis (c : PoseChart) (t : K) :
    c.boostFrame (axis t) = c.f.boostFrame c.β c.z (c.l,t) := by
  rw [boostFrame_wing, Z_axis, a_axis]

private theorem price_det_four {M : M4} {p : ℝ} (h : Price p M) :
    Price (4 * p) M.det := by
  rw [Matrix.det_apply']
  refine Price.sum (fun σ _ => ?_)
  simpa using (Price.intCast (σ.sign : ℤ)).mul
    (Price.prod (s := Finset.univ) (fun i _ => h.entry (σ i) i))

theorem Valid.fit {r : Gear} {g} {b} {c : PoseChart} (hc : c.Valid g r b)
    (hb : ExactPrice b c.β) (hb0 : 0 ≤ b) (hsep : fee r ≤ b)
    {y} (hy : y ∈ c.cell b) : (c.boostFrame y).Fit b where
  nonneg := hb0
  α := hb
  jac := (hc.jac.price hy).mono (by linarith only [hb0, hsep])
  inv := (hc.jac_inv_price hy).mono (by linarith only [hsep])
  det := (price_det_four (hc.jac.price hy)).mono (by linarith only [hsep,hb0])
  low := by
    change Low _ (c.jac y).det
    rw [hc.jac_det]
    exact ((hb.pow 4).low.mul (hc.frame_low hy)).mono
      (by push_cast; linarith only [hsep])

theorem boostFrame_metric (c : PoseChart) (g : K4 → M4) (y : K4) :
    let φ := algebraMap K KC
    (c.boostFrame y).metric ((g (c.hit y)).map φ) = (c.pulled g y).map φ := by
  intro φ
  have e (x : K) (M : M4) : (x • M).map φ = φ x • M.map φ := by
    ext i j : 1; exact map_mul φ _ _
  rw [pulled, e, Matrix.map_mul, Matrix.map_mul, map_inv₀, map_pow]
  rfl

end PoseChart

namespace Wing

private theorem volume_ne {r : Gear} {g} (hn : Nominal r g) (x) :
    volume (g x) ≠ 0 := by
  have e := K.sq_sqrt (neg_nonneg.mpr (hn.det_neg x).le)
  unfold volume
  intro h; rw [h, zero_pow (by decide)] at e
  exact (neg_pos.mpr (hn.det_neg x)).ne e

namespace Posed

variable {r : Gear} {g} {f : Wing K} {z a}
    (hp : f.Posed r g z a) (hn : Nominal r g)
include hp hn

theorem fee (β : K) :
    (f.boostFrame β z a).fee =
      ↑(β ^ 4 * f.area g 0 z a ^ 2 / volume (g (f.hit z a))) := by
  have hv := volume_ne hn (f.hit z a)
  have hd : (PoseChart.boost β).det = β ^ 4 := by
    simp [PoseChart.boost, PoseChart.weights, Fin.prod_univ_four]
    ring
  apply congrArg (fun x : K => (x : KC))
  rw [← hp.abs_det_frame_mul_volume hn, ← mul_assoc, mul_div_cancel_right₀ _ hv]
  change |(f.frame 0 z a * PoseChart.boost β).det| = _
  rw [Matrix.det_mul, hd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 4), mul_comm]

theorem boost_volume {β : K} (hb : β ≠ 0) :
    (f.boostFrame β z a).volume (volume (g (f.hit z a))) =
      ↑(f.area g 0 z a ^ 2) := by
  have hv := volume_ne hn (f.hit z a)
  let φ := algebraMap K KC
  rw [Boost.Frame.volume, hp.fee hn]
  change (φ β ^ 4)⁻¹ * φ _ * φ _ = φ _
  rw [mul_assoc, ← map_mul, div_mul_cancel₀ _ hv, map_mul, map_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ ((map_ne_zero φ).mpr hb))]
end Posed
end Wing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
