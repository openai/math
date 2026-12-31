module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RiggingBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.PrescribingOutputHorizontalCurl
public import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.VectorCalculus.DifferentialOperators

/-!
# Triangular changes between label systems

Ramps (triangular matrices) and their action on one- and two-form
components. These are the matrices for frame columns throughout the
interior, when comparing inserted vs full chart or release vs port.
The tilt in them, like the translation, is constant across a
horizontal slice of a patch.

For fast winding, U's frame columns are those of the port at
the wound point, changed by a ramp. When comparing U and T
the bind is a shear and we can transfer in either frame system.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Rigging

open Set Filter VortexLayer
open scoped ContDiff Topology FastVector

/-- The matrix given by the identity on horizontal vectors,
and by $(b,r)$ on the vertical vector. -/
def ramp (r : ℝ) (b : R2) : Mat 3 3 :=
  vertScale r + outer (put b 0) ez

/-- For the action on two-forms. -/
def aft (r : ℝ) (b : R2) : Mat 3 3 :=
  zoom r 1 - outer (put b 0) ez

lemma ramp_apply (r : ℝ) (b : R2) (u : R3) :
    ramp r b u = put (hor u + u 2 • b) (r * u 2) := by
  apply coord_ext <;> simp [ramp, outer_apply, ez]

lemma aft_apply (r : ℝ) (b : R2) (u : R3) :
    aft r b u = put (r • hor u - u 2 • b) (u 2) := by
  apply coord_ext <;> simp [aft, outer_apply, ez]

lemma transp_ramp_apply (r : ℝ) (b : R2) (u : R3) :
    transp (ramp r b) u = put (hor u) (dot b (hor u) + r * u 2) := by
  have hd (x y : R3) : dot x y = dot (hor x) (hor y) + x 2 * y 2 := by
    rw [← dot_put, put_hor, put_hor]
  ext i
  rw [← dot_unitVec_right, dot_transp, ← dot_unitVec_right, hd, ramp_apply, hor_put, put_2]
  rw [dot_add_right, dot_smul_right, dot_comm (hor u) b,
    hd (put _ _) _, hor_put, put_2]; ring

lemma norm_ramp_le (r : ℝ) (b : R2) : ‖ramp r b‖ ≤ max 1 |r| + ‖b‖ :=
  (norm_add_le ..).trans (add_le_add (norm_vertScale_le r)
    ((norm_outer_le (put b 0) ez).trans (by simp)))

lemma norm_aft_le (r : ℝ) (b : R2) : ‖aft r b‖ ≤ max 1 |r| + ‖b‖ :=
  (norm_sub_le ..).trans (add_le_add ((norm_zoom r 1).trans (by rw [abs_one, max_comm]))
    ((norm_outer_le (put b 0) ez).trans (by simp)))

lemma aft_eq {r : ℝ} (hr : r ≠ 0) (b : R2) : aft r b = r • (ramp r b).inverse := by
  have eq : ramp r b * (r⁻¹ • aft r b) = 1 := by
    ext u : 1
    rw [mul_apply_eq_comp, smul_apply,
      map_smul, one_apply_eq_self, ramp_apply, aft_apply,
      hor_put, put_2, sub_add_cancel, put_smul, put_hor, inv_smul_smul₀ hr]
  have nz : (ramp r b).det ≠ 0 := by
    apply left_ne_zero_of_mul (b := (r⁻¹ • aft r b).det)
    rw [← mat_det_mul, eq, mat_det_one]
    exact one_ne_zero
  replace eq := congrArg ((ramp r b).inverse * ·) eq
  rw [← mul_assoc, mat_inverse_mul nz, one_mul, mul_one] at eq
  rw [← eq, smul_inv_smul₀ hr]

/-- Tilt across vertical frame unit k. -/
def tilt (Φ : R3 → R3) (k : ℝ) (x : R3) :=
  k • hor (fderiv ℝ Φ x ez)

namespace Maps

variable {B : Flat} {Φ : R3 → R3} {v : ℝ} (h : Rigging.Maps B Φ v)
include h

/-- Shape of the change at a given input vertical scale k. -/
lemma ramp_eq {x} (hx : x ∈ B.dom) (k : ℝ) :
    fderiv ℝ Φ x * vertScale k = ramp (v*k) (tilt Φ k x) := by
  ext u : 1
  rw [mul_apply_eq_comp, ramp_apply, vertScale_apply, h.jac_put _ hx]
  apply coord_ext
  · simp [tilt, smul_smul, mul_comm k]
  · simp [h.ez_vert]; ring

variable {S : Set R3} (cv : Convex ℝ S) (sub : S ⊆ B.dom)
include cv sub

lemma shift {x y} (hx : x ∈ S) (hy : y ∈ S) (hz : y 2 = x 2) :
    Φ y = Φ x + (y - x) := by
  simpa only [one_smul] using h.chord cv sub hx hy hz

lemma tilt_shift {x y} (hx : S ∈ 𝓝 x) (hy : S ∈ 𝓝 y)
    (hz : y 2 = x 2) (k : ℝ) :
    tilt Φ k y = tilt Φ k x := by
  have eq : (fun z => Φ (z + (y-x))) =ᶠ[𝓝 x] fun z => Φ z + (y-x) := by
    have hy' : Tendsto (fun z => z + (y-x)) (𝓝 x) (𝓝 y) := by
      simpa [ContinuousAt] using (continuousAt_id (x := x)).add_const (y-x)
    filter_upwards [hx, hy' hy] with z a b using by
      rw [h.shift cv sub a b (by simp [hz]), add_sub_cancel_left]
  have e := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, fderiv_add_const, add_sub_cancel] at e
  unfold tilt; rw [e]

end Maps

/-! ## Bind and wind -/

namespace OK

variable {d : Rigging} (h : d.OK) {x : R3}
include h

lemma bind_dom (hx : x ∈ d.T.dom) : d.bind x ∈ d.U.dom :=
  h.chartU.hot _ (by rw [h.insertion.bind _ hx]; norm_num)

lemma bind_room (i) (hx : x ∈ d.n.T.room i) : d.bind x ∈ d.n.U.room i :=
  ⟨(h.insertion.room i _ hx).1.trans (by norm_num),
    (h.insertion.room i _ hx).2.trans (by norm_num)⟩

lemma δ_range :
    (d.p.tierBudget 30500)⁻¹ ≤ d.port.δ ∧ d.port.δ ≤ d.p.tierBudget 30500 := by
  constructor <;> payfund [h.port.size.1, h.port.size.2]

lemma wind_dome (hx : x ∈ d.U.dom) : d.h • d.wind x ∈ d.port.dome := by
  have lt : 5 * d.port.e < d.port.δ := by payfund [h.δ_range]
  exact ⟨(h.exit.horizontal _ hx).1.trans_lt lt, (h.exit.horizontal _ hx).2.trans_lt lt⟩

lemma wind_inside (hx : x ∈ d.U.dom) : d.wind x ∈ d.port.inside := by
  have a {z : ℝ} (hz : |d.h * z| ≤ 5 * d.port.e) : |z| ≤ 0.1 * d.port.period := by
    rw [abs_mul, abs_of_pos (by payfund [h.pitch])] at hz
    payfund [h.pitch, h.δ_range, hz]
  exact ⟨a (h.exit.horizontal _ hx).1, a (h.exit.horizontal _ hx).2⟩

lemma tilt_bind (k : ℝ) (x : R3) :
    ‖tilt d.bind k x‖ ≤ d.p.tierBudget 221000 * |k| := by
  have hb := (h.insertion.coarse 1 x).fderiv_le (by payfund []) le_rfl
  rw [tilt, norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [fderiv_comp _ hor.differentiableAt (h.insertion.maps.diff _), hor.fderiv] at hb
  exact ((hor.comp (fderiv ℝ d.bind x)).le_opNorm ez).trans (by
    rw [norm_ez, mul_one]; exact hb.trans (by payfund []))

private lemma wind_deriv (hx : x ∈ d.U.dom) :
    ‖(fderiv ℝ d.wind x).comp (vertScale (d.Sc^2)⁻¹)‖ ≤ d.p.tierBudget 112000 := by
  have e := ((h.exit.maps.diff _).hasFDerivAt.comp 0
    ((vertScale (d.Sc^2)⁻¹).hasFDerivAt.const_add x)).fderiv
  simp only [Function.comp_def, map_zero, add_zero] at e
  have hj := h.exit.jet 1 x hx
  rw [jetSeminorm, jetNorm_one, e, add_sub_cancel_left] at hj
  payfund [hj]

lemma tilt_wind (k : ℝ) (hx : x ∈ d.U.dom) :
    ‖tilt d.wind k x‖ ≤ d.p.tierBudget 112000 * d.Sc^2 * |k| := by
  have le := ((fderiv ℝ d.wind x).comp (vertScale (d.Sc^2)⁻¹)).le_of_opNorm_le
    (h.wind_deriv hx) ez
  rw [ContinuousLinearMap.comp_apply, vertScale_ez, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by payfund [h.pitch]), norm_ez] at le
  rw [tilt, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_hor_le _).trans (by payfund [h.pitch, le])) (abs_nonneg _)

lemma col_bind (fast : Bool) {t : ℝ} (ht : t ∈ Icc release d.s) (hx : x ∈ d.T.dom) :
    (d.frame d.T fast).col t x =
      (d.frame d.U fast).col t (d.bind x) *
      ramp 1 (tilt d.bind ((d.frame d.U fast).k t) x) := by
  let k := if fast then d.Q⁻¹ else (d.R t ^ 3)⁻¹
  have eq : d.T.F t = d.U.F t ∘ d.bind := rfl
  have mm : vertScale k * ramp 1 (tilt d.bind k x) = ramp (1*k) (tilt d.bind k x) := by
    ext u : 1; rw [mul_apply_eq_comp, ramp_apply, vertScale_put, ramp_apply, one_mul, one_mul]
  change fderiv ℝ (d.T.F t) x * vertScale k =
    fderiv ℝ (d.U.F t) (d.bind x) * vertScale k * ramp 1 (tilt d.bind k x)
  rw [eq, fderiv_comp _ (h.chartU.chart.diff ht (h.bind_dom hx)) (h.insertion.maps.diff _),
    mul_assoc, mm, ← h.insertion.maps.ramp_eq hx, ← mul_assoc]
  rfl

lemma col_wind (hx : x ∈ d.U.dom) :
    d.fastU.col release x =
      fderiv ℝ d.port.cell (d.wind x) * ramp d.q⁻¹ (tilt d.wind d.Q⁻¹ x) := by
  have eq : d.U.F release =ᶠ[𝓝 x] d.port.cell ∘ d.wind :=
    (h.chartU.chart.dom_open.eventually_mem hx).mono h.exit.place
  have diff : DifferentiableAt ℝ d.port.cell (d.wind x) :=
    (h.port.chart.diff (mem_univ 0) (h.wind_dome hx)).comp _
      (by fun_prop)
  have num : d.q⁻¹ = d.Sc^2 * d.Q⁻¹ := by payfund [h.pitch, h.q]
  change fderiv ℝ (d.U.F release) x * vertScale d.Q⁻¹ = _
  rw [eq.fderiv_eq, fderiv_comp _ diff (h.exit.maps.diff _), num,
    ← h.exit.maps.ramp_eq hx, ← mul_assoc]
  rfl

end OK

end VorticityPreparation.LayerGeneration.Rigging

namespace VorticityPreparation.VortexLayer.Frame

open scoped FastVector

/-- Reading the state before longitude moving. -/
def still (q : Frame) (t : ℝ) (m w : R3 → R3) (x : R3) :=
  GS.pack (q.pullM t x (m (q.F t x))) (q.pullW t x (w (q.F t x))) 0 0

lemma readState_zero (q : Frame) (t : ℝ) (m w : R3 → R3) :
    q.readState t m w 0 = q.still t m w := by
  funext x
  simp [readState, state, grad_op.zero, still]

end VorticityPreparation.VortexLayer.Frame

end

end OAI.MathematicalPhysics.NavierStokes
