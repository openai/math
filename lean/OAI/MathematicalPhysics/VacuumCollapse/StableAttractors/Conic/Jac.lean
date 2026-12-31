module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.R
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import Mathlib.Analysis.Calculus.Deriv.Abs -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
import Mathlib.LinearAlgebra.Matrix.SchurComplement -- internal
import Mathlib.Tactic.Module -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI

-- internal

/-!
# Cone Jacobian through the vertex

Use solid labels `y` (log radius = vertex time), and divide displacement
from the axis by signed duration. To compute determinant, precompose
by `stretch`, scaling just the radial direction by minus the duration.
Then all columns vanish at the vertex; dividing them, we see the
spatial frame. Hence `reg_smooth` for the renormalized Jacobian `jacReg`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic

set_option autoImplicit false
set_option synthInstance.maxSize 512

open Filter Topology Veil
open scoped Accelerate

variable {x : Pt} {y : X 3}

public lemma Extensions.ContDiffAt.then_of {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {k : WithTop ℕ∞} {x : E} {y : F} {f : E → F} {g : F → G}
    (hg : ContDiffAt ℝ k g y) (hf : ContDiffAt ℝ k f x) (h : f x = y) :
    ContDiffAt ℝ k (fun z => g (f z)) x := /-impl-/ by
  subst y; exact hg.comp x hf

/-! ### Coordinates -/

public lemma label_plug (hy : y ≠ 0) : Label (plug y) := /-impl-/ by
  rw [Label, plug, X.tail_cons]
  exact ang_mem hy

public lemma plug_reg (hy : y ≠ 0) : CAt ⊤ plug y := /-impl-/ by
  unfold plug CAt; fun_prop (disch := positivity)

-- begin internal

lemma len_solid (hx : X.tail x ≠ 0) : len (solid x) = Real.exp (x 0) := by
  rw [solid, len_smul, abs_of_pos (Real.exp_pos _), len_ang hx, mul_one]

lemma solid_nz (hx : X.tail x ≠ 0) : solid x ≠ 0 :=
  len_pos.mp (by rw [len_solid hx]; positivity)

-- end internal

public lemma solid_ne (hx : Label x) : solid x ≠ 0 := /-impl-/
  solid_nz (ne_zero_of_mem_shell hx)

public lemma plug_solid (hx : Label x) : plug (solid x) = x := /-impl-/ by
  rw [plug, len_solid (ne_zero_of_mem_shell hx), Real.log_exp,
    solid, ang_smul (Real.exp_pos _), ang_of_mem hx, ang_of_mem hx, X.cons_tail]

public lemma solid_plug (hy : y ≠ 0) : solid (plug y) = y := /-impl-/ by
  rw [solid, plug, X.cons_zero, X.tail_cons, ang_of_mem (ang_mem hy),
    Real.exp_log (len_pos.mpr hy), len_smul_ang]

public lemma solid_reg (hx : Label x) : CAt ⊤ solid x := /-impl-/ by
  have h := ne_zero_of_mem_shell hx
  unfold solid CAt; fun_prop (disch := assumption)

/-! ### General regular label -/

variable {a : Axis} {G : Pt → Mat 4} {t : ℝ}

open Conic.Extensions

public lemma send_reg (h : Regular a G x t) :
    CAt ⊤ (Function.uncurry (send a G)) (t, solid x) := /-impl-/
  ((X.tailL 3).contDiff.contDiffAt).comp _
    ((h.clear.fire_reg h.launch).then_of
      (((plug_reg (solid_ne h.label)).comp (t, solid x) (f := Prod.snd)
        contDiffAt_snd).prodMk contDiffAt_fst)
      (by simp [plug_solid h.label]))

public lemma send_eq (a : Axis) (G : Pt → Mat 4) (t : ℝ) (y : X 3) :
    X.cons t (send a G t y) = a.fire G (plug y) t := /-impl-/ by
  unfold send Axis.fire Sky.hit Ray.event
  rw [X.tail_cons]

public lemma send_det (h : Regular a G x t) (ht : t ≠ x 0) :
    (jac (send a G t) (solid x)).det ≠ 0 := /-impl-/ by
  obtain ⟨dec, hd⟩ := h.decoder ht
  let back z := solid (dec (X.cons t z))
  have hy := solid_ne h.label
  have h₁ : dec (a.fire G x t) = x := hd.forward.self_of_nhds h.label
  have hm : CAt ⊤ (send a G t) (solid x) :=
    without_expected_type
      (send_reg h).then_of (x := solid x) ((contDiffAt_const (c := t)).prodMk contDiffAt_id) rfl
  have hc : CAt ⊤ (X.cons t) (send a G t (solid x)) := by unfold CAt; fun_prop
  have hb : CAt ⊤ back (send a G t (solid x)) :=
    without_expected_type
      ((solid_reg h.label).then_of hd.smooth h₁).then_of hc (by rw [send_eq, plug_solid h.label])
  have hp : Tendsto (fun z => (plug z, t)) (𝓝 (solid x)) (𝓝 (x, t)) := by
    simpa only [plug_solid h.label] using
      (plug_reg hy).continuousAt.prodMk_nhds (tendsto_const_nhds (x := t))
  have he : back ∘ send a G t =ᶠ[𝓝 (solid x)] id := by
    filter_upwards [hp.eventually hd.forward, eventually_ne_nhds hy] with z hzd hz
    simp only [Function.comp_apply, back, send_eq, id_eq]
    rw [hzd (label_plug hz), solid_plug hz]
  have hh := congrArg Mat.det (jac_congr he)
  rw [jac_comp (hb.differentiableAt (by simp)) (hm.differentiableAt (by simp)),
    jac_id, Mat.det_mm, Mat.det_one] at hh
  exact right_ne_zero_of_mul_eq_one hh

public lemma reg_pos (h : Regular a G x t) : 0 < jacReg a G x t := /-impl-/ by
  unfold jacReg jacFire
  split
  · exact abs_pos.mpr h.launch.frame_det.ne'
  · next ht =>
      exact div_pos (mul_pos (abs_pos.mpr (send_det h ht)) (Real.exp_pos _))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))

-- begin internal

/-! ### Radial stretching -/

def stamp (y : X 3) := Real.log (len y)

lemma stamp_reg (hy : y ≠ 0) : CAt ⊤ stamp y := by
  unfold stamp CAt; fun_prop (disch := positivity)

lemma stamp_rad (hy : y ≠ 0) : fderiv ℝ stamp y y = 1 := by
  have h : len y ≠ 0 := len_ne_zero.mpr hy
  unfold stamp
  rw [((differentiableAt_len hy).hasFDerivAt.log h).fderiv,
    smul_apply, smul_eq_mul, fderiv_len hy, ← len_sq_dot]
  field_simp

lemma rank_det (f : X 3 →L[ℝ] ℝ) (v : X 3) :
    (Mat.ofCLM (ContinuousLinearMap.id ℝ _ + f.smulRight v)).det = 1 + f v := by
  let row : X 3 := fun i => f (axis (X 3) i)
  unfold Mat.det
  convert Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) v row using 1
  · congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Mat.ofCLM, X, row, mul_comm]
  · rw [dotProduct_comm]
    congr 1
    conv_lhs => rw [← Axes.expansion v]
    simp only [map_sum, map_smul]
    rfl

/-- `d` is flight duration. -/
def stretch (y : X 3) (d : ℝ) :=
  ContinuousLinearMap.id ℝ _ + (fderiv ℝ stamp y).smulRight ((-1-d) • y)

lemma det_stretch (hy : y ≠ 0) (d : ℝ) :
    (Mat.ofCLM (stretch y d)).det = -d := by
  rw [stretch, rank_det, map_smul, stamp_rad hy, smul_eq_mul]; ring

lemma stamp_stretch (hy : y ≠ 0) (d : ℝ) (v : X 3) :
    fderiv ℝ stamp y (stretch y d v) = -d * fderiv ℝ stamp y v := by
  simp [stretch, stamp_rad hy]; ring

/-! ### Displacement -/

lemma plug_zero (y : X 3) : plug y 0 = stamp y := X.cons_zero _ _

lemma stamp_solid (hx : X.tail x ≠ 0) : stamp (solid x) = x 0 := by
  rw [stamp, len_solid hx, Real.log_exp]

lemma at_start (hy : y ≠ 0) (ha : a.GoodAt G (stamp y)) :
    send a G (stamp y) y = a.path (stamp y) ∧
    HasDerivAt (fun u => send a G u y - a.path u)
      ((a.frame (stamp y)).mv (ang y)) (stamp y) := by
  have hg : TemporalAt 2 G (a.pos (stamp y)) :=
    ⟨ha.at_pos.smooth.of_le (WithTop.coe_le_coe.mpr le_top), ha.at_pos.eventually_temporal⟩
  unfold send Axis.fire
  rw [plug_zero, plug, X.tail_cons]
  constructor
  · have h := Sky.hit_self hg (ang_mem hy)
    rw [a.pos_time] at h
    rw [h, Axis.pos, X.tail_cons]
  · have h := Sky.tangent hg (ang_mem hy)
    rw [a.pos_time, Mat.skyVec,
      Oriented.skyFrame_mv hg.eventually_temporal.self_of_nhds, one_smul] at h
    have h' := ((X.tailL 3).hasFDerivAt.comp_hasDerivAt _ h).sub ha.path.self_of_nhds
    rw [X.tailL_apply, X.tail_cons, sub_neg_eq_add, sub_add_cancel] at h'
    rw [ha.frame.self_of_nhds]
    exact h'

def gap (a : Axis) (G : Pt → Mat 4) (p : ℝ × X 3) := send a G p.1 p.2 - a.path p.1

lemma gap_reg (hy : y ≠ 0) (ha : a.GoodAt G (stamp y)) :
    CAt ⊤ (gap a G) (stamp y, y) := by
  have hx := label_plug hy
  rw [← plug_zero] at ha ⊢
  have h : Regular a G (plug y) (plug y 0) :=
    ⟨hx, ha, ha.clear hx, fun h => False.elim (h rfl)⟩
  have hs := send_reg h
  rw [solid_plug hy] at hs
  exact hs.sub (ha.path_reg.comp _ (f := Prod.fst) contDiffAt_fst)

/-- Displacement divided by duration, scaled so that at the vertex
this is the frame applied to y. -/
def V (a : Axis) (G : Pt → Mat 4) (t : ℝ) (y : X 3) : X 3 :=
  Real.exp t • slopeAt (gap a G) (stamp y, y) (1, 0) (t - stamp y)

lemma via_V (hy : y ≠ 0) (ha : a.GoodAt G (stamp y)) (t : ℝ) :
    send a G t y = a.path t + (Real.exp t)⁻¹ • (t - stamp y) • V a G t y := by
  rw [V, smul_comm (t - stamp y), inv_smul_smul₀ (Real.exp_pos t).ne', smul_slopeAt]
  simp [gap, (at_start hy ha).1]

lemma V_start (hy : y ≠ 0) (ha : a.GoodAt G (stamp y)) :
    V a G (stamp y) y = (a.frame (stamp y)).mv y := by
  rw [V, sub_self, slopeAt_zero]
  have h : HasDerivAt (fun u => (u, y)) (1, 0) (stamp y) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hg := (gap_reg hy ha).differentiableAt (by simp)
  rw [(hg.hasFDerivAt.comp_hasDerivAt_of_eq _ h rfl).unique (at_start hy ha).2, ← Mat.mv_smul,
    stamp, Real.exp_log (len_pos.mpr hy), len_smul_ang]

lemma V_reg (hy : y ≠ 0) (ha : a.GoodAt G (stamp y)) :
    CAt ⊤ (Function.uncurry (V a G)) (stamp y, y) := by
  have hg := gap_reg hy ha
  have h := (stamp_reg hy).comp (stamp y, y) (f := Prod.snd) contDiffAt_snd
  exact contDiffAt_fst.exp.smul
    (contDiffAt_slopeAt (f := gap a G)
      (h.prodMk contDiffAt_snd) (contDiffAt_const (c := (1, 0))) (contDiffAt_fst.sub h)
      (by simpa using hg) (by simpa using hg))

/-! ### Regularized derivative matrix -/

/-- Up to a unit factor: multiply radial column by minus duration,
then divide all columns by duration. -/
def band (a : Axis) (G : Pt → Mat 4) (t : ℝ) (y : X 3) : Mat 3 :=
  Mat.ofCLM ((fderiv ℝ (V a G t) y).comp (stretch y (t - stamp y)) +
    (fderiv ℝ stamp y).smulRight (V a G t y))

lemma band_jac (hy : y ≠ 0) (ha : a.GoodAt G (stamp y))
    (hv : DifferentiableAt ℝ (V a G t) y) :
    (jac (send a G t) y).mm (Mat.ofCLM (stretch y (t - stamp y))) =
      ((Real.exp t)⁻¹ * (t - stamp y)) • band a G t y := by
  have he : send a G t =ᶠ[𝓝 y] fun z => a.path t +
      (Real.exp t)⁻¹ • (t - stamp z) • V a G t z := by
    filter_upwards [eventually_ne_nhds hy,
      (stamp_reg hy).continuousAt.eventually ha.near] with z hz ha'
    exact via_V hz ha' _
  have hs := (stamp_reg hy).differentiableAt (by simp)
  apply Mat.ext_mv; intro v
  rw [Mat.mm_mv, jac_mv, he.fderiv_eq, fderiv_const_add,
    fderiv_fun_const_smul ((hs.const_sub t).fun_smul hv),
    fderiv_fun_smul (hs.const_sub _) hv, fderiv_const_sub]
  simp [band, stamp_stretch hy]
  module

/-- In tangential directions `stretch y 0 v`, same derivative
whether varying y at fixed time or along the graph of `stamp`. -/
lemma along_stamp {F : ℝ → X 3 → X 3} (hy : y ≠ 0)
    (h : DifferentiableAt ℝ (Function.uncurry F) (stamp y, y)) (v : X 3) :
    fderiv ℝ (fun z => F (stamp z) z) y (stretch y 0 v) =
    fderiv ℝ (F (stamp y)) y (stretch y 0 v) := by
  let K := Function.uncurry F
  change fderiv ℝ (K ∘ fun z => (stamp z, z)) y _ =
    fderiv ℝ (K ∘ fun z => (stamp y, z)) y _
  have hs := (stamp_reg hy).differentiableAt (by simp)
  have hi : HasFDerivAt (fun z => z) (ContinuousLinearMap.id ℝ _) y := hasFDerivAt_id y
  rw [fderiv_comp y (f := fun z => (stamp z, z)) h (hs.prodMk differentiableAt_id),
      fderiv_comp y (f := fun z => (stamp y, z)) h (by fun_prop),
      (hs.hasFDerivAt.prodMk hi).fderiv,
      ((hasFDerivAt_const (stamp y) y).prodMk hi).fderiv]
  simp [stamp_stretch hy]

lemma band_axis (hy : y ≠ 0) (ha : a.GoodAt G (stamp y)) :
    band a G (stamp y) y = a.frame (stamp y) := by
  have hv := (V_reg hy ha).differentiableAt (by simp)
  have hf := ha.frame_reg.differentiableAt (by simp)
  have he : (fun z => V a G (stamp z) z) =ᶠ[𝓝 y] fun z => (a.frame (stamp z)).mv z := by
    filter_upwards [eventually_ne_nhds hy,
      (stamp_reg hy).continuousAt.eventually ha.near] with z hz ha'
    exact V_start hz ha'
  have hg : DifferentiableAt ℝ (Function.uncurry <| fun t => (a.frame t).mv) (stamp y, y) :=
    Mat.smooth_mv.differentiable (by simp) _ |>.comp _
      ((hf.comp (stamp y, y) differentiableAt_fst).prodMk differentiableAt_snd)
  apply Mat.ext_mv; intro v
  simp only [band, sub_self, Mat.mv_ofCLM, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  rw [← along_stamp hy hv, he.fderiv_eq, along_stamp hy hg, he.eq_of_nhds,
    show (a.frame (stamp y)).mv = ⇑(a.frame (stamp y)).clm from rfl,
    ContinuousLinearMap.fderiv]
  simp [stretch, -Mat.clm_apply]

lemma partial_reg {F : ℝ → X 3 → X 3}
    (hf : CAt ⊤ (Function.uncurry F) (t, y)) :
    CAt ⊤ (fun p : ℝ × X 3 => fderiv ℝ (F p.1) p.2) (t, y) :=
  ContDiffAt.fderiv (f := fun p : ℝ × X 3 => F p.1)
    (hf.comp ((t, y), y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)

lemma band_reg (hy : y ≠ 0)
    (hv : CAt ⊤ (Function.uncurry (V a G)) (t, y)) :
    CAt ⊤ (Function.uncurry (band a G)) (t, y) := by
  have hs := stamp_reg hy
  have hd := hs.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)
  have hD := hd.comp (t, y) (f := Prod.snd) contDiffAt_snd
  have hst : CAt ⊤ (fun p : ℝ × X 3 => stretch p.2 (p.1 - stamp p.2)) (t, y) :=
    (contDiffAt_const (c := ContinuousLinearMap.id ℝ _)).add <|
      hD.smulRight (((contDiffAt_const (c := -1)).sub <|
        contDiffAt_fst.sub (hs.comp (t, y) (f := Prod.snd) contDiffAt_snd)).smul contDiffAt_snd)
  have hh := ((partial_reg hv).clm_comp hst).add (hD.smulRight hv)
  exact Mat.clmEquiv.symm.contDiff.contDiffAt.comp (t, y) hh

/-! ### Smoothness -/

lemma band_vertex (hx : X.tail x ≠ 0) (ha : a.GoodAt G (x 0)) :
    band a G (x 0) (solid x) = a.frame (x 0) := by
  rw [← stamp_solid hx] at ha ⊢
  exact band_axis (solid_nz hx) ha

lemma reg_eq (hx : X.tail x ≠ 0) (ha : a.GoodAt G (x 0))
    (hv : DifferentiableAt ℝ (Function.uncurry (V a G)) (t, solid x)) :
    jacReg a G x t =
      |(band a G t (solid x)).det| * (Real.exp t)⁻¹ ^ 3 * Real.exp (3 * x 0) := by
  by_cases ht : t = x 0
  · subst t
    rw [band_vertex hx ha, jacReg, ite_eq_left rfl,
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul]
    field_simp
  -- Off vertex, take determinants.
  have hy := solid_nz hx
  rw [← stamp_solid hx] at ha
  have hd := band_jac hy ha (t := t) (hv.comp (solid x) (f := Prod.mk t) (by fun_prop))
  have hd' := congrArg (fun M : Mat 3 => |M.det|) hd
  rw [Mat.det_mm, det_stretch hy, Mat.det_smul, stamp_solid hx, mul_pow,
    abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (show 0 < (Real.exp t)⁻¹ ^ 3 by positivity),
    pow_succ (t - x 0) 2, abs_mul, abs_pow, sq_abs] at hd'
  rw [jacReg, ite_eq_right ht, jacFire, div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr ht))]
  apply mul_left_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr ht))
  linear_combination Real.exp (3 * x 0) * hd'

lemma reg_vertex (hx : Label x) (ha : a.GoodAt G (x 0)) :
    CAt ⊤ (Function.uncurry (jacReg a G)) (x, x 0) := by
  have hn := ne_zero_of_mem_shell hx
  have hy := solid_ne hx
  have hv : CAt ⊤ (Function.uncurry (V a G)) (x 0, solid x) := by
    rw [← stamp_solid hn] at ha ⊢; exact V_reg hy ha
  have hb := band_vertex hn ha
  have hd := (band_reg hy hv).det.abs (by
    dsimp only [Function.uncurry]; rw [hb]; exact ha.frame_det.ne')
  have hc := (solid_reg hx).comp (x, x 0) (f := Prod.fst) contDiffAt_fst
  have hp := contDiffAt_snd.prodMk hc
  have hz : CAt ⊤ (fun p : Pt × ℝ => p.1 0) (x, x 0) := by unfold CAt; fun_prop
  have hf := ((hd.then_of hp rfl).mul
    ((contDiffAt_snd.exp.inv (Real.exp_pos _).ne').pow 3)).mul
      ((contDiffAt_const (c := 3)).mul hz).exp
  refine hf.congr_of_eventuallyEq ?_
  have ht : ContinuousAt (fun p : Pt × ℝ => X.tail p.1) (x, x 0) := by fun_prop
  filter_upwards [ht.eventually_ne hn, hz.continuousAt.eventually ha.near,
    hp.continuousAt.eventually ((hv.of_le (m := 1) (by simp)).eventually (by simp))]
      with p hn ha hv
  exact reg_eq hn ha (hv.differentiableAt (by simp))

-- end internal

public lemma reg_smooth (h : Regular a G x t) :
    CAt ⊤ (Function.uncurry (jacReg a G)) (x, t) := /-impl-/ by
  by_cases ht : t = x 0
  · subst t; exact reg_vertex h.label h.launch
  have hj : CAt ⊤ (fun p : ℝ × X 3 => jac (send a G p.1) p.2) (t, solid x) :=
    without_expected_type
      Mat.clmEquiv.symm.contDiff.contDiffAt.comp _ (partial_reg (send_reg h))
  have hd := hj.det.abs (send_det h ht)
  have hm := hd.then_of (contDiffAt_snd.prodMk
    ((solid_reg h.label).comp (x, t) (f := Prod.fst) contDiffAt_fst)) rfl
  have hz : CAt ⊤ (fun p : Pt × ℝ => p.1 0) (x, t) := by unfold CAt; fun_prop
  have hp := (hm.mul ((contDiffAt_const (c := 3)).mul hz).exp).div
    ((contDiffAt_snd.sub hz).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr ht))
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd.sub hz.continuousAt).eventually_ne
    (sub_ne_zero.mpr ht)] with z hz'
  exact ite_eq_right (sub_ne_zero.mp hz')

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic
