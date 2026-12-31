module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WeightCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reduced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Wave reduction

Implementation of `Reduced`. We work directly with equations in coordinates.
Cf. CLK NF reduction; here using instead the Cartan Yang–Mills system
and a gauge on its frame coefficients. Steps:

* Naturality and scaling (use Yang–Mills identities).
* Separate the wave principal part from a smooth lower-order profile.
* Triangularity at flat backgrounds by homogeneity.
* Smooth divided difference and indicial calculation for improving
  a residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reduction

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Cartan Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions NP.Extensions

@[expose] public section

/-! ## Smoothness -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞ω}
    {b : E → Mat 4 4} {w : E → WVal} {dw : E → Fin 4 → WVal}

lemma cd_inverse (hb : ContDiffAt ℝ k b x) (hw : ContDiffAt ℝ k w x)
    (hr : RegularPair (b x) (w x)) :
    ContDiffAt ℝ k (fun y => inverse (b y) (w y)) x :=
  (cd_metric (cd_decode hb hw)).matrix_inv hr.2

lemma cd_driver (hb : ContDiffAt ℝ k b x) (hw : ContDiffAt ℝ k w x)
    (hr : RegularPair (b x) (w x)) (hdw : ContDiffAt ℝ k dw x) :
    ContDiffAt ℝ k (fun y => driver (b y) (w y) (dw y)) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((cd_inverse hb hw hr).matrix_elem i j).smul (ContDiffAt.sum fun l _ =>
      (hb.matrix_elem l j).smul <| contDiffAt_pi.mpr fun p =>
        contDiffAt_pi.mp (contDiffAt_pi.mp hdw i) (l, p))

lemma isOpen_reg : IsOpen {p : Mat 4 4 × WVal | RegularPair p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hc : ContDiffAt ℝ ∞ (fun q : _ × _ => metric (decode q.1 q.2)) p :=
    cd_metric (cd_decode contDiffAt_fst contDiffAt_snd)
  exact (continuousAt_fst.matrix_det.eventually_ne hp.1).and
    (hc.continuousAt.matrix_det.eventually_ne hp.2)

lemma di {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

lemma evdi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by simp)).eventually (by decide)).mono
    fun _ h => h.differentiableAt one_ne_zero

end

lemma cd_grad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {x} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (grad f) x :=
  hf.grad le_rfl

section

variable {b w h x} (H : FieldsAt b w h x)
include H

lemma regular_cx : Regular (cx b w) ∞ x where
  cd := cd_decode H.cdB H.cdW
  eventually_good := (H.cdB.continuousAt.prodMk_nhds H.cdW.continuousAt |>.eventually
    (isOpen_reg.mem_nhds H.reg)).mono fun _ hy => ⟨skew_decode _ _, hy.2⟩

lemma cd_drive : ContDiffAt ℝ ∞ (drive b w) x :=
  cd_driver H.cdB H.cdW H.reg (cd_grad H.cdW)

lemma cd_gauge : ContDiffAt ℝ ∞ (gauge b w h) x :=
  cd_lower ((cd_drive H).sub H.cdH)

variable [YMAPI]

lemma cd_residual : ContDiffAt ℝ ∞ (residual b w h) x := by
  have hy := YMAPI.ym_cd (regular_cx H)
  refine cd_encode H.cdB (contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp hy i).add ?_) H.reg.1
  have ha := contDiffAt_pi.mp (regular_cx H).cd i
  have hg := cd_gauge H
  exact ((hg.pd i le_rfl).add (ha.matrix_mul hg)).sub (hg.matrix_mul ha)

lemma reduced_eq :
    reduced (cx b w) (gauge b w h) x = decode (b x) (residual b w h x) :=
  (decode_encode H.reg.1 (YMAPI.reduced_skew ((regular_cx H).of_le (by decide))
    (di (cd_gauge H)) (Eventually.of_forall fun _ => skew_lower _))).symm

end

/-! ## Coordinate pullback -/

lemma metric_mul (b k : Mat 4 4) (w : WVal) :
    metric (decode (b * k) w) = pull (metric (decode b w)) k := by
  have he : e (decode (b * k) w) = framePull (e (decode b w)) k := by
    funext i
    rw [framePull, evalOne_e, e, decode_mul]; rfl
  rw [metric, he, gram_framePull, metric]

lemma reg_mul_iff (b k : Mat 4 4) (w : WVal) :
    RegularPair (b * k) w ↔ RegularPair b w ∧ k.det ≠ 0 := by
  rw [RegularPair, RegularPair, det_mul, mul_ne_zero_iff, metric_mul, pull_det_ne_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩

lemma driver_slot (b : Mat 4 4) (w : WVal) (dw : Fin 4 → WVal) (p : PairIdx) :
    driver b w dw p =
      ∑ l, bil (inverse b w) (fun i => dw i (l, p)) (b l) := by
  simp only [driver, wRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    bil, mulVec, dotProduct, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma drive_pull (b : BField) {w : WField} {f : V 4 → V 4} {x}
    (hw : DifferentiableAt ℝ w (f x)) (hf : DifferentiableAt ℝ f x)
    (hd : (jacmat f x).det ≠ 0) :
    drive (pullB b f) (w ∘ f) x = drive b w (f x) := by
  funext p
  rw [drive, drive, driver_slot, driver_slot, inverse, inverse, pullB, metric_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : (fun i => grad (w ∘ f) x i (l, p))
      = (jacmat f x)ᵀ *ᵥ fun i => grad w (f x) i (l, p) := by
    funext i
    rw [grad, pd_comp hw hf, fderiv_apply_eq_sum_pd, Finset.sum_apply]
    rfl
  have he' : (b (f x) * jacmat f x) l = (jacmat f x)ᵀ *ᵥ b (f x) l := by
    rw [mulVec_transpose]; rfl
  rw [he, he', bil_inv_pull _ hd]; rfl

lemma cx_pull (b w f) : cx (pullB b f) (w ∘ f) = pullback (cx b w) f :=
  funext fun x => funext fun i => decode_mul (b (f x)) (jacmat f x) (w (f x)) i

section

variable {b w h x} {f : V 4 → V 4} (H : FieldsAt b w h (f x))
  (hf : ContDiffAt ℝ ∞ f x) (hd : (jacmat f x).det ≠ 0)
include H hf hd

lemma gauge_pull :
    gauge (pullB b f) (w ∘ f) (h ∘ f) =ᶠ[𝓝 x] gauge b w h ∘ f := by
  filter_upwards [evdi hf, hf.continuousAt.eventually (evdi H.cdW),
    (hf.jacmat (r := ∞) le_rfl).continuousAt.matrix_det.eventually_ne hd]
    with y hf' hw hd'
  rw [gauge, drive_pull b hw hf' hd']; rfl

lemma pull_fields [YMAPI] :
    FieldsAt (pullB b f) (w ∘ f) (h ∘ f) x ∧
    drive (pullB b f) (w ∘ f) x = drive b w (f x) ∧
    residual (pullB b f) (w ∘ f) (h ∘ f) x = residual b w h (f x) := by
  refine ⟨⟨(reg_mul_iff ..).mpr ⟨H.reg, hd⟩,
      (H.cdB.comp x hf).matrix_mul (hf.jacmat le_rfl), H.cdW.comp x hf, H.cdH.comp x hf⟩,
    drive_pull b (di H.cdW) (di hf) hd, ?_⟩
  rw [residual, YMAPI.reduced_congr .rfl (gauge_pull H hf hd), cx_pull,
    YMAPI.reduced_pullback (hf.of_le (by decide)) hd
      ((regular_cx H).of_le (by decide)) (di (cd_gauge H))]
  exact encode_pull _ _ hd

end

/-! ## Scaling -/

lemma inverse_scale (b : Mat 4 4) (w : WVal) (d : ℝ) :
    inverse b (scaleW d w) = inverse b w := by
  rw [inverse, metric_decode_scaleW]; rfl

lemma reg_scale_iff (b : Mat 4 4) (w : WVal) (d : ℝ) :
    RegularPair b (scaleW d w) ↔ RegularPair b w := by
  rw [RegularPair, metric_decode_scaleW]; rfl

lemma cx_zoom {d : ℝ} (hd : 0 < d) (b w x) :
    cx (zoom d b) (zoomW d w) x = boostA d (cx b w (d • x)) :=
  decode_scaleW hd.ne' _ _

def dil (d : ℝ) (x : V 4) : V 4 := d • x

lemma cd_dil (d : ℝ) (x) : ContDiffAt ℝ ∞ (dil d) x :=
  contDiffAt_id.const_smul d

lemma cd_zoom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {d : ℝ} {x : V 4} (hf : ContDiffAt ℝ ∞ f (d • x)) :
    ContDiffAt ℝ ∞ (zoom d f) x :=
  hf.comp x (cd_dil d x)

lemma pd_dil (d : ℝ) (x : V 4) (i : Fin 4) :
    pd i (dil d) x = d • Pi.single i 1 :=
  pd_clm (d • ContinuousLinearMap.id ℝ (V 4))

lemma jac_dil (d : ℝ) (x : V 4) : jacmat (dil d) x = d • 1 := by
  ext i j
  rw [jacmat_apply, pd_dil, Pi.smul_apply, Pi.single_apply, Matrix.smul_apply, Matrix.one_apply]

lemma jac_dil_det {d : ℝ} (hd : d ≠ 0) (x) : (jacmat (dil d) x).det ≠ 0 := by
  rw [jac_dil, det_smul, det_one, mul_one]
  exact pow_ne_zero _ hd

lemma pd_zoom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {d : ℝ} {x : V 4} (hf : DifferentiableAt ℝ f (d • x))
    (i : Fin 4) :
    pd i (zoom d f) x = d • pd i f (d • x) := by
  change pd i (f ∘ dil d) x = _
  rw [pd_comp (f := dil d) hf (di (cd_dil d x)), pd_dil, map_smul]; rfl

lemma pd_zoomW {w : WField} {d : ℝ} {x : V 4}
    (hw : DifferentiableAt ℝ w (d • x)) (i : Fin 4) :
    pd i (zoomW d w) x = d • scaleW d (pd i w (d • x)) := by
  have hz : DifferentiableAt ℝ (zoom d w) x := hw.comp x (di (cd_dil d x))
  calc
    _ = scaleW d (pd i (zoom d w) x) := pd_clm_comp (lin_scaleW d).realCLM hz
    _ = _ := by rw [pd_zoom hw, (lin_scaleW d).map_smul]

lemma drive_zoom (b : BField) {w : WField} {d : ℝ} {x : V 4}
    (hw : DifferentiableAt ℝ w (d • x)) :
    drive (zoom d b) (zoomW d w) x = zoomH d (drive b w) x := by
  have he (i j) : wRow (grad (zoomW d w) x i) j =
      scaleH d (wRow (grad w (d • x) i) j) := by
    rw [grad, pd_zoomW hw, scaleH_eq]; rfl
  have hi : inverse (zoom d b x) (zoomW d w x) = inverse (b (d • x)) (w (d • x)) :=
    inverse_scale ..
  change _ = scaleH d (drive b w (d • x))
  simp only [drive, driver, hi, he, (lin_scaleH d).map_fsum, (lin_scaleH d).map_smul]
  rfl

lemma gauge_zoom (b : BField) (h : HField) {w : WField} {d : ℝ}
    (hd : d ≠ 0) {x : V 4} (hw : DifferentiableAt ℝ w (d • x)) :
    gauge (zoom d b) (zoomW d w) (zoomH d h) x =
      d ^ 2 • boostAdj d (gauge b w h (d • x)) := by
  rw [gauge, drive_zoom b hw, zoomH, zoomH, ← (lin_scaleH d).map_sub, lower_scaleH hd]
  rfl

lemma pullB_dil (b : BField) (d : ℝ) (x : V 4) :
    pullB b (dil d) x = d • b (d • x) := by
  rw [pullB, jac_dil, Matrix.mul_smul, Matrix.mul_one]; rfl

/-- Encoding after also changing units of b, for the pure gauge boost. -/
lemma decode_dil {d : ℝ} (hd : d ≠ 0) (b : BField) (w : WVal) (x) (i) :
    decode (zoom d b x) (scaleW d w) i =
      boostAdj d (decode (pullB b (dil d) x) w i) := by
  rw [decode_scaleW hd, pullB_dil, decode_smul_left, Pi.smul_apply,
    (lin_boostAdj d).map_smul]
  rfl

lemma reduced_boost [YMAPI] {A : Conn} {s : V 4 → Mat 6 6} {x} {d : ℝ}
    (hd : d ≠ 0) (ha : Regular A ∞ x) (hs : ContDiffAt ℝ ∞ s x) (i) :
    reduced (fun y j => boostAdj d (A y j)) (fun y => d ^ 2 • boostAdj d (s y)) x i =
      d ^ 2 • boostAdj d (reduced A s x i) := by
  simpa only [boostAdj, inv_boost hd] using
    YMAPI.reduced_boost (ha.of_le (by decide)) (di hs) (isGauge_boost hd).iso (boost_X d) i

lemma scaling [YMAPI] {b w h x} {d : ℝ} (hd : 0 < d)
    (H : FieldsAt b w h (d • x)) :
    FieldsAt (zoom d b) (zoomW d w) (zoomH d h) x ∧
    drive (zoom d b) (zoomW d w) x = zoomH d (drive b w) x ∧
    residual (zoom d b) (zoomW d w) (zoomH d h) x =
      d ^ 2 • zoomW d (residual b w h) x := by
  refine ⟨⟨(reg_scale_iff ..).mpr H.reg, cd_zoom H.cdB,
    cd_scaleW contDiffAt_const (cd_zoom H.cdW),
    cd_scaleH contDiffAt_const (cd_zoom H.cdH)⟩, drive_zoom b (di H.cdW), ?_⟩
  let b' := pullB b (dil d)
  let w' := w ∘ dil d
  let h' := h ∘ dil d
  obtain ⟨Hp, -, hp⟩ := pull_fields (f := dil d) H (cd_dil d x) (jac_dil_det hd.ne' x)
  have hg : gauge (zoom d b) (zoomW d w) (zoomH d h) =ᶠ[𝓝 x]
      fun y => d ^ 2 • boostAdj d (gauge b' w' h' y) := by
    filter_upwards [gauge_pull (f := dil d) H (cd_dil d x) (jac_dil_det hd.ne' x),
      (cd_dil d x).continuousAt.eventually (evdi H.cdW)] with y e hw
    rw [gauge_zoom b h hd.ne' hw, e]
    rfl
  have ha : cx (zoom d b) (zoomW d w) =
      fun y i => boostAdj d (cx b' w' y i) :=
    funext fun y => funext fun i => decode_dil hd.ne' b (w' y) y i
  let z := zoomW d (residual b w h) x
  have he : reduced (cx (zoom d b) (zoomW d w))
      (gauge (zoom d b) (zoomW d w) (zoomH d h)) x =
      d ^ 2 • decode (zoom d b x) z := by
    rw [YMAPI.reduced_congr .rfl hg, ha]
    funext i
    rw [reduced_boost hd.ne' (regular_cx Hp) (cd_gauge Hp), reduced_eq Hp, hp,
      ← decode_dil hd.ne']
    rfl
  rw [residual, he, (lin_encode _).map_smul, zoom, encode_decode H.reg.1]

theorem makeReducedAPI [YMAPI] : ReducedAPI where
  isOpen_reg := isOpen_reg
  cd_inverse hp := cd_inverse contDiffAt_fst contDiffAt_snd hp
  cd_driver hp := cd_driver contDiffAt_fst contDiffAt_snd.fst hp contDiffAt_snd.snd
  regular_cx := regular_cx
  cd_drive := cd_drive
  cd_gauge := cd_gauge
  cd_residual H := cd_residual H
  reduced_eq H := reduced_eq H
  cx_pull := cx_pull
  pull H hf hd := pull_fields H hf hd
  cx_zoom := cx_zoom
  scaling := scaling

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Reduction.makeReducedAPI

end

/-! ## Lower order profile

We compute first-order expressions such as curvature and gauge as
functions of a "first pack": the values and first derivatives of
b,w, and the value of h.

For derivatives of such expressions we use the chain rule, splitting
the tangent to the first pack into two parts:
* a term with no second derivatives of w, which goes into our profile;
* the second derivatives of w. We have to compute this part of
  the linearization explicitly—but this is easy because of affine
  dependence of the first-order expressions on the first derivatives.
-/

abbrev First := (Mat 4 4 × (Fin 4 → Mat 4 4)) × WJet × HVal

def first (p : Pack) : First := ((p.1.1.1, p.1.1.2.1), p.2, p.1.2.1)

def tangent (p : Pack) (i : Fin 4) : First :=
  ((p.1.1.2.1 i, p.1.1.2.2 i), (p.2.2 i, 0), p.1.2.2 i)

def second (v : Fin 4 → WVal) : First := (0, (0, v), 0)

def initPack (b : BField) (w : WField) (h : HField) (x : V 4) : First :=
  ((b x, grad b x), (w x, grad w x), h x)

section

variable (q : First)

def Reg : Prop := RegularPair q.1.1 q.2.1.1
def vv : Mat 4 4 := inverse q.1.1 q.2.1.1
def aa : Fiber := decode q.1.1 q.2.1.1

def da (i : Fin 4) : Fiber :=
  decode (q.1.2 i) q.2.1.1 + decode q.1.1 (q.2.1.2 i)

def dg (i : Fin 4) : Mat 4 4 :=
  fderiv ℝ metric (aa q) (da q i)

def christ (i j k : Fin 4) : ℝ :=
  2⁻¹ * ∑ l, vv q i l * (dg q j k l + dg q k j l - dg q l j k)

def ff (j k : Fin 4) : Mat 6 6 :=
  da q j k - da q k j + aa q j * aa q k - aa q k * aa q j

def gg : Mat 6 6 :=
  lower (driver q.1.1 q.2.1.1 q.2.1.2 - q.2.2)

end

section

variable (q : First) (t : Fin 4 → First)

def nabla (i j k : Fin 4) : Mat 6 6 :=
  fderiv ℝ ff q (t i) j k +
    aa q i * ff q j k - ff q j k * aa q i -
    (∑ l, christ q l i j • ff q l k) -
    (∑ l, christ q l i k • ff q j l)

def gaugeD (k : Fin 4) : Mat 6 6 :=
  fderiv ℝ gg q (t k) + aa q k * gg q - gg q * aa q k

def reducedFrom : Fiber :=
  fun k => (∑ i, ∑ j, vv q i j • nabla q t i j k) + gaugeD q t k

end

public def lowerOrder (p : Pack) : WVal :=
  encode p.1.1.1 (reducedFrom (first p) (tangent p))

/-! ### Smoothness of the profile -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {q : E → First} (hq : ContDiffAt ℝ ∞ q x)
include hq

lemma cd_aa : ContDiffAt ℝ ∞ (fun y => aa (q y)) x :=
  cd_decode hq.fst.fst hq.snd.fst.fst

lemma cd_da (j) : ContDiffAt ℝ ∞ (fun y => da (q y) j) x :=
  (cd_decode (contDiffAt_pi.mp hq.fst.snd j) hq.snd.fst.fst).add
    (cd_decode hq.fst.fst (contDiffAt_pi.mp hq.snd.fst.snd j))

lemma cd_dg (j) : ContDiffAt ℝ ∞ (fun y => dg (q y) j) x := by
  have hc : ContDiffAt ℝ ∞ metric (aa (q x)) := cd_metric contDiffAt_id
  exact ((hc.fderiv_right (m := ∞) le_rfl).comp x (cd_aa hq)).clm_apply (cd_da hq j)

lemma cd_ff : ContDiffAt ℝ ∞ (fun y => ff (q y)) x := by
  have ha := contDiffAt_pi.mp (cd_aa hq)
  have hd j := contDiffAt_pi.mp (cd_da hq j)
  exact contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
    (((hd j k).sub (hd k j)).add ((ha j).matrix_mul (ha k))).sub ((ha k).matrix_mul (ha j))

variable (hr : Reg (q x))
include hr

lemma cd_vv : ContDiffAt ℝ ∞ (fun y => vv (q y)) x :=
  cd_inverse hq.fst.fst hq.snd.fst.fst hr

lemma cd_christ (i j k) : ContDiffAt ℝ ∞ (fun y => christ (q y) i j k) x :=
  contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
    ((cd_vv hq hr).matrix_elem i l).mul
      ((((cd_dg hq j).matrix_elem k l).add ((cd_dg hq k).matrix_elem j l)).sub
        ((cd_dg hq l).matrix_elem j k)))

lemma cd_gg : ContDiffAt ℝ ∞ (fun y => gg (q y)) x :=
  cd_lower ((cd_driver hq.fst.fst hq.snd.fst.fst hr hq.snd.fst.snd).sub hq.snd.snd)

variable {t : E → Fin 4 → First} (ht : ContDiffAt ℝ ∞ t x)
include ht

lemma cd_nabla (i j k) :
    ContDiffAt ℝ ∞ (fun y => nabla (q y) (t y) i j k) x := by
  have hf₀ : ContDiffAt ℝ ∞ ff (q x) := cd_ff contDiffAt_id
  have hd₀ := ((hf₀.fderiv_right (m := ∞) le_rfl).comp x hq).clm_apply (contDiffAt_pi.mp ht i)
  have hd := contDiffAt_pi.mp (contDiffAt_pi.mp hd₀ j) k
  have ha := contDiffAt_pi.mp (cd_aa hq) i
  have hf j := contDiffAt_pi.mp (contDiffAt_pi.mp (cd_ff hq) j)
  have h1 := (hd.add (ha.matrix_mul (hf j k))).sub ((hf j k).matrix_mul ha)
  exact (h1.sub (ContDiffAt.sum fun l _ => (cd_christ hq hr l i j).smul (hf l k))).sub
    (ContDiffAt.sum fun l _ => (cd_christ hq hr l i k).smul (hf j l))

lemma cd_gaugeD (k) : ContDiffAt ℝ ∞ (fun y => gaugeD (q y) (t y) k) x := by
  have hg₀ : ContDiffAt ℝ ∞ gg (q x) := cd_gg contDiffAt_id hr
  have hd := ((hg₀.fderiv_right (m := ∞) le_rfl).comp x hq).clm_apply (contDiffAt_pi.mp ht k)
  have ha := contDiffAt_pi.mp (cd_aa hq) k
  have hg := cd_gg hq hr
  exact (hd.add (ha.matrix_mul hg)).sub (hg.matrix_mul ha)

lemma cd_reducedFrom : ContDiffAt ℝ ∞ (fun y => reducedFrom (q y) (t y)) x :=
  contDiffAt_pi.mpr fun k => (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((cd_vv hq hr).matrix_elem i j).smul (cd_nabla hq hr ht i j k)).add (cd_gaugeD hq hr ht k)

end

lemma cd_lowerOrder {p : Pack} (hp : RegularPair p.1.1.1 p.2.1) :
    ContDiffAt ℝ ∞ lowerOrder p := by
  have h : ContDiffAt ℝ ∞ id p := contDiffAt_id
  have hf : ContDiffAt ℝ ∞ first p :=
    (h.fst.fst.fst.prodMk h.fst.fst.snd.fst).prodMk (h.snd.prodMk h.fst.snd.fst)
  have ht : ContDiffAt ℝ ∞ tangent p := contDiffAt_pi.mpr fun i =>
    ((contDiffAt_pi.mp h.fst.fst.snd.fst i).prodMk
      (contDiffAt_pi.mp h.fst.fst.snd.snd i)).prodMk
        (((contDiffAt_pi.mp h.snd.snd i).prodMk contDiffAt_const).prodMk
          (contDiffAt_pi.mp h.fst.snd.snd i))
  exact cd_encode h.fst.fst.fst (cd_reducedFrom hf hp ht) hp.1

/-! ### Principal-part calculation -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma ray_deriv (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

lemma ray_comp {x : E} {f : E → F} (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  apply HasFDerivAt.comp_hasDerivAt _ _ (ray_deriv x v)
  simpa only [zero_smul, add_zero] using hf.hasFDerivAt

lemma along_affine {x v : E} {f : E → F} {w : F} (hf : DifferentiableAt ℝ f x)
    (he : ∀ t : ℝ, f (x + t • v) = f x + t • w) :
    fderiv ℝ f x v = w := by
  have h := ray_comp hf v
  simp_rw [he] at h
  exact h.unique (ray_deriv _ _)

end

section

variable (q : First) (v : Fin 4 → WVal)

lemma step_second (t : ℝ) :
    q + t • second v = (q.1, (q.2.1.1, q.2.1.2 + t • v), q.2.2) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ rfl) ?_) <;> simp [second]

lemma da_step (t : ℝ) (i) :
    da (q + t • second v) i = da q i + t • decode q.1.1 (v i) := by
  rw [step_second]
  simp only [da, Pi.add_apply, Pi.smul_apply, (lin_decode _).map_add,
    (lin_decode _).map_smul, add_assoc]

lemma dff_second :
    fderiv ℝ ff q (second v) =
      fun j k => decode q.1.1 (v j) k - decode q.1.1 (v k) j := by
  have hc : ContDiffAt ℝ ∞ ff q := cd_ff contDiffAt_id
  apply along_affine (di hc)
  intro t
  have ha : aa (q + t • second v) = aa q := by rw [step_second]; rfl
  funext j k
  simp only [ff, ha, da_step, Pi.add_apply, Pi.smul_apply, smul_sub]
  abel

lemma gg_expr :
    gg q =
      (∑ i, ∑ j, vv q i j • decode q.1.1 (q.2.1.2 i) j) - lower q.2.2 := by
  simp only [gg, driver, lin_lower.map_sub, lin_lower.map_fsum, lin_lower.map_smul,
    vv, decode]

lemma dgg_second (hr : Reg q) :
    fderiv ℝ gg q (second v) = ∑ i, ∑ j, vv q i j • decode q.1.1 (v i) j := by
  have hc : ContDiffAt ℝ ∞ gg q := cd_gg contDiffAt_id hr
  apply along_affine (di hc)
  intro t
  simp only [gg_expr, step_second, vv, Pi.add_apply, Pi.smul_apply, (lin_decode _).map_add,
    (lin_decode _).map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm t]
  abel

end

lemma principal_part {q} (hr : Reg q) (t : Fin 4 → First) (v : Fin 4 → Fin 4 → WVal)
    (hs : ∀ i j, v i j = v j i) :
    reducedFrom q (fun i => t i + second (v i)) =
      decode q.1.1 (∑ i, ∑ j, vv q i j • v i j) + reducedFrom q t := by
  have hn (i j k) : nabla q (fun i => t i + second (v i)) i j k =
      decode q.1.1 (v i j) k - decode q.1.1 (v k i) j + nabla q t i j k := by
    simp only [nabla, map_add, dff_second, Pi.add_apply]
    rw [hs k i]; abel
  have hg (k) : gaugeD q (fun i => t i + second (v i)) k =
      (∑ i, ∑ j, vv q i j • decode q.1.1 (v k i) j) + gaugeD q t k := by
    rw [gaugeD, gaugeD, map_add, dgg_second _ _ hr]
    abel
  funext k
  simp only [reducedFrom, hn, hg, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Pi.add_apply, (lin_decode _).map_fsum,
    (lin_decode _).map_smul, Finset.sum_apply, Pi.smul_apply]
  abel

/-! ### Relating the symbols to the fields -/

def hess (w : WField) (x : V 4) (i j : Fin 4) : WVal := pd i (pd j w) x

lemma pd_grad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : V 4 → E} {x} (hw : ContDiffAt ℝ ∞ w x) (i) :
    pd i (grad w) x = fun j => pd i (pd j w) x :=
  funext fun j => (pd_apply (di (cd_grad hw)) j).symm

lemma pd_cx {b : BField} {w : WField} {x} (hb : DifferentiableAt ℝ b x)
    (hw : DifferentiableAt ℝ w x) (h) (i) :
    pd i (cx b w) x = da (initPack b w h x) i :=
  pd_bilinear decodeCLM hb hw

section

variable {b w h x} (H : FieldsAt b w h x)
include H

lemma cd_initPack : ContDiffAt ℝ ∞ (initPack b w h) x :=
  (H.cdB.prodMk (cd_grad H.cdB)).prodMk ((H.cdW.prodMk (cd_grad H.cdW)).prodMk H.cdH)

lemma pd_initPack (i) :
    pd i (initPack b w h) x = tangent (pack b w h x) i + second (hess w x i) := by
  have hb := di (H.cdB.prodMk (cd_grad H.cdB))
  have hw := di (H.cdW.prodMk (cd_grad H.cdW))
  unfold initPack
  rw [pd_prodMk hb (hw.prodMk (di H.cdH)),
    pd_prodMk (di H.cdB) (di (cd_grad H.cdB)), pd_prodMk hw (di H.cdH),
    pd_prodMk (di H.cdW) (di (cd_grad H.cdW)), pd_grad H.cdB, pd_grad H.cdW]
  have he (p : First) (v) :
      p + second v = (p.1, (p.2.1.1, p.2.1.2 + v), p.2.2) := by
    simpa only [one_smul] using step_second p v 1
  rw [he]
  simp only [tangent, zero_add]; rfl

lemma gamma_eq (i j k) : Gamma (cx b w) x i j k = christ (initPack b w h x) i j k := by
  have hd (l) : pd l (fun y => metric (cx b w y)) x = dg (initPack b w h x) l := by
    have hc : ContDiffAt ℝ ∞ metric (cx b w x) := cd_metric contDiffAt_id
    change pd l (metric ∘ cx b w) x = _
    rw [pd_comp (di hc) (di (regular_cx H).cd), pd_cx (di H.cdB) (di H.cdW) h]
    rfl
  simp only [Gamma, Coord.christ, hd]; rfl

lemma f_eq : F (cx b w) =ᶠ[𝓝 x] ff ∘ initPack b w h := by
  filter_upwards [evdi H.cdB, evdi H.cdW] with y hb hw
  funext j k
  rw [F, pd_cx hb hw h, pd_cx hb hw h]
  rfl

lemma reduced_symbol :
    reduced (cx b w) (gauge b w h) x =
      reducedFrom (initPack b w h x) (grad (initPack b w h) x) := by
  have hf : ContDiffAt ℝ ∞ ff (initPack b w h x) := cd_ff contDiffAt_id
  have hg : ContDiffAt ℝ ∞ gg (initPack b w h x) := cd_gg contDiffAt_id H.reg
  have he : gauge b w h = gg ∘ initPack b w h := rfl
  funext k
  simp only [reduced, ym, nablaF, adD, gamma_eq H, (f_eq H).eq_of_nhds,
    (f_eq H).pd_eq, he, pd_comp (di hf) (di (cd_initPack H)),
    pd_comp (di hg) (di (cd_initPack H))]
  rfl

lemma wave_eq :
    residual b w h x =
      wavePrincipal (inverse (b x) (w x)) w x + lowerOrder (pack b w h x) := by
  have he : grad (initPack b w h) x =
      fun i => tangent (pack b w h x) i + second (hess w x i) :=
    funext (pd_initPack H)
  have hs (i j) : hess w x i j = hess w x j i :=
    pd_comm (H.cdW.of_le (by decide)) i j
  have hr : Reg (initPack b w h x) := H.reg
  rw [residual, reduced_symbol H, he, principal_part hr _ _ hs, (lin_encode _).map_add]
  change encode (b x) (decode (b x) (wavePrincipal _ w x)) + _ = _
  rw [encode_decode H.reg.1]
  rfl

end

/-! ## Triangularity at a flat background

We get this from the scaling identity for the *full* operator, not
by an explicit linearization. Use test fields with zero Hessian and
vary the 1-jet. Dilation by 2 already suffices; at an invariant
background the linearization intertwines the two diagonal actions.
The output eigenvalue in grade i cannot come from any input in grades
≤ i, even from a differentiated input.
-/

public lemma bJet_constant (b : Mat 4 4) (x) : bJet (fun _ => b) x = (b, 0) := by
  rw [bJet, grad_const]
  have he (j : Fin 4) : pd j (fun _ : V 4 => b) = fun _ => 0 := funext fun _ => pd_const _
  simp only [he, pd_const]
  rfl

public lemma pack_constant (b : Mat 4 4) (w : WVal) (x) :
    pack (fun _ => b) (fun _ => w) (fun _ => (0 : HVal)) x = constantPack b w := by
  rw [pack, bJet_constant, grad_const, grad_const]; rfl

def affine (j : WJet) : WField := fun x => j.1 + evalOne j.2 x

def affinePack (b : Mat 4 4) (j : WJet) : Pack := (((b, 0), 0), j)

lemma affine_zero (j : WJet) : affine j 0 = j.1 := by
  rw [affine, evalOne_zero, add_zero]

lemma affine_fields {b : Mat 4 4} {j : WJet} (hr : RegularPair b j.1) :
    FieldsAt (fun _ => b) (affine j) (fun _ => 0) 0 where
  reg := by rw [affine_zero]; exact hr
  cdB := contDiffAt_const
  cdW := contDiffAt_const.add (cd_evalOne contDiffAt_const contDiffAt_id)
  cdH := contDiffAt_const

lemma pd_affine (j : WJet) (i : Fin 4) : pd i (affine j) = fun _ => j.2 i := by
  funext x
  have hl : IsLinearMap ℝ (evalOne j.2) := ⟨evalOne_add _, evalOne_smul _⟩
  unfold affine
  rw [pd_const_add]
  calc
    _ = evalOne j.2 (Pi.single i 1) := pd_clm hl.realCLM
    _ = _ := evalOne_single ..

lemma residual_affine {b : Mat 4 4} {j : WJet} (hr : RegularPair b j.1) :
    residual (fun _ => b) (affine j) (fun _ => 0) 0 =
      lowerOrder (affinePack b j) := by
  have he : grad (affine j) 0 = j.2 := funext fun i => congrFun (pd_affine j i) 0
  rw [wave_eq (affine_fields hr), pack, bJet_constant, affine_zero, grad_const, he]
  simp only [wavePrincipal, pd_affine, pd_const, smul_zero, Finset.sum_const_zero,
    zero_add]
  rfl

def scaleJet (d : ℝ) (j : WJet) : WJet :=
  (scaleW d j.1, fun i => d • scaleW d (j.2 i))

lemma zoom_affine (d : ℝ) (j : WJet) :
    zoomW d (affine j) = affine (scaleJet d j) := by
  funext x
  simp only [zoomW, zoom, affine, evalOne, scaleJet, (lin_scaleW d).map_add,
    (lin_scaleW d).map_fsum, (lin_scaleW d).map_smul, Pi.smul_apply,
    smul_eq_mul, mul_smul, smul_comm d]

section
variable [YMAPI] {b : Mat 4 4} {w : WVal}

lemma low_double {j : WJet} (hr : RegularPair b j.1) :
    lowerOrder (affinePack b (scaleJet 2 j)) =
      (2 : ℝ) ^ 2 • scaleW 2 (lowerOrder (affinePack b j)) := by
  have H : FieldsAt (fun _ => b) (affine j) (fun _ => 0) ((2 : ℝ) • 0) := by
    rw [smul_zero]
    exact affine_fields hr
  have he := (scaling (by norm_num) H).2.2
  have hz : zoomH 2 (fun _ => 0) = fun _ => 0 := funext fun _ => (lin_scaleH 2).map_zero
  rw [zoom_affine, hz] at he
  have hr' : RegularPair b (scaleJet 2 j).1 := (reg_scale_iff _ _ _).mpr hr
  rw [← residual_affine hr', ← residual_affine hr]
  unfold zoomW zoom at he
  rwa [smul_zero] at he

variable (hr : RegularPair b w) (hw : scaleW 2 w = w)
include hr hw

lemma dlow_double (j : WJet) :
    fderiv ℝ lowerOrder (constantPack b w) (0, scaleJet 2 j) =
      (2 : ℝ) ^ 2 • scaleW 2 (fderiv ℝ lowerOrder (constantPack b w) (0, j)) := by
  have hd : DifferentiableAt ℝ lowerOrder (constantPack b w) :=
    di (cd_lowerOrder hr)
  let L : WVal →L[ℝ] WVal := (2 : ℝ) ^ 2 • (lin_scaleW 2).realCLM
  refine (ray_comp hd (0, scaleJet 2 j)).unique ?_
  refine (L.hasFDerivAt.comp_hasDerivAt _ (ray_comp hd (0, j))).congr_of_eventuallyEq ?_
  have ht : ContinuousAt (fun t : ℝ => (b, w + t • j.1)) 0 :=
    continuousAt_const.prodMk (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  have hr' : RegularPair b (w + (0 : ℝ) • j.1) := by rwa [zero_smul, add_zero]
  filter_upwards [ht.eventually (isOpen_reg.mem_nhds hr')] with t h
  have hp (j' : WJet) : constantPack b w + t • ((0, j') : Pack) =
      affinePack b (w + t • j'.1, t • j'.2) := by
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [constantPack, affinePack]
  have hs : (w + t • (scaleJet 2 j).1, t • (scaleJet 2 j).2) =
      scaleJet 2 (w + t • j.1, t • j.2) := by
    apply Prod.ext
    · simp only [scaleJet, (lin_scaleW 2).map_add, hw, (lin_scaleW 2).map_smul]
    · funext i
      simp only [scaleJet, Pi.smul_apply, (lin_scaleW 2).map_smul]
      exact smul_comm ..
  rw [Function.comp_apply, hp, hp, hs]
  exact low_double h

end

lemma in_image (i : Slot) (v : WJet)
    (hv : ∀ k : Slot, grade i < grade k → v.1 k = 0 ∧ ∀ j, v.2 j k = 0) :
    ∃ u, v = (2 : ℝ) ^ ((grade i).val + 2) • u - scaleJet 2 u := by
  let n := (grade i).val + 2
  let solve (m : ℕ) (z : ℝ) := z / (2 ^ n - 2 ^ m)
  have eqn (m : ℕ) (z : ℝ) (h : n ≤ m → z = 0) :
      z = 2 ^ n * solve m z - 2 ^ m * solve m z := by
    rw [← sub_mul]
    rcases lt_or_ge m n with hlt | hge
    · have hn : (2 : ℝ) ^ m < 2 ^ n := pow_lt_pow_right₀ (by norm_num) hlt
      exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hn.ne')).symm
    · simp [solve, h hge]
  refine ⟨(fun k => solve (grade k).val (v.1 k),
    fun j k => solve ((grade k).val + 1) (v.2 j k)), Prod.ext ?_ ?_⟩
  · funext k
    exact eqn (grade k).val (v.1 k) fun _ => (hv k (by omega)).1
  · funext j k
    have he := eqn ((grade k).val + 1) (v.2 j k) fun _ => (hv k (by omega)).2 j
    rw [pow_succ' _ (grade k).val] at he
    rw [mul_assoc] at he
    exact he

lemma triangular [YMAPI] {b w} (hr : RegularPair b w) (hw : scaleW 2 w = w)
    (i : Slot) (v : WJet)
    (hv : ∀ k : Slot, grade i < grade k → v.1 k = 0 ∧ ∀ j, v.2 j k = 0) :
    fderiv ℝ lowerOrder (constantPack b w) (0, v) i = 0 := by
  obtain ⟨u, hu⟩ := in_image i v hv
  have hu' : ((0, v) : Pack) =
      (2 : ℝ) ^ ((grade i).val + 2) • ((0, u) : Pack) - (0, scaleJet 2 u) :=
    Prod.ext (by simp) hu
  rw [hu', map_sub, map_smul, dlow_double hr hw, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, scaleW, smul_eq_mul, smul_eq_mul, pow_add, mul_comm _ ((2 : ℝ) ^ 2),
    mul_assoc, sub_self]

@[instance_reducible, expose] public def makeProfile : Profile := ⟨lowerOrder⟩

public theorem makeProfileAPI [YMAPI] : @ProfileAPI makeProfile := by
  let := makeProfile
  exact ⟨cd_lowerOrder, wave_eq, fun hr hw => triangular hr (hw 2 (by norm_num))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Reduction.makeProfile SmoothBranching.NP.Reduction.makeProfileAPI

/-! ## Smooth divided difference

A variant of `chord` which doesn't require smoothness at intermediate points.
-/

@[expose] public section

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def deltaQ (g : E → F) (x : E) (t : ℝ) (v : E) : F :=
  if t = 0 then fderiv ℝ g x v else t⁻¹ • (g (x + t • v) - g x)

lemma deltaQ_zero (g : E → F) (x v : E) :
    deltaQ g x 0 v = fderiv ℝ g x v := ite_eq_left rfl

lemma smul_deltaQ (g : E → F) (x : E) (t : ℝ) (v : E) :
    t • deltaQ g x t v = g (x + t • v) - g x := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, zero_smul, add_zero, sub_self]
  · rw [deltaQ, ite_eq_right ht, smul_smul, mul_inv_cancel₀ ht, one_smul]

lemma cd_deltaQ [CompleteSpace F] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X} {x v : X → E} {t : X → ℝ} {g : E → F}
    (hx : ContDiffAt ℝ ∞ x p) (ht : ContDiffAt ℝ ∞ t p) (hv : ContDiffAt ℝ ∞ v p)
    (h : ContDiffAt ℝ ∞ g (x p)) (h' : ContDiffAt ℝ ∞ g (x p + t p • v p)) :
    ContDiffAt ℝ ∞ (fun y => deltaQ g (x y) (t y) (v y)) p := by
  have hx' : ContDiffAt ℝ ∞ (fun y => x y + t y • v y) p := hx.add (ht.smul hv)
  by_cases hp : t p = 0
  · have hs : segment ℝ (x p + t p • v p) (x p) = {x p} := by simp [hp]
    have hc : ContDiffAt ℝ ∞ (chord g) (x p + t p • v p, x p) :=
      contDiffAt_chord (by rw [hs]; rintro _ rfl; exact h) (by decide)
    apply ((hc.comp p (hx'.prodMk hx)).clm_apply hv).congr_of_eventuallyEq
    filter_upwards [(hx'.prodMk hx).continuousAt.eventually (eventually_chord_apply_sub (f := g)
      (by rw [hs]; rintro _ rfl; exact h.of_le (by decide)))] with y he
    change deltaQ g (x y) (t y) (v y) = chord g (x y + t y • v y, x y) (v y)
    by_cases hy : t y = 0
    · rw [hy, deltaQ_zero, zero_smul, add_zero, chord_diag]
    · apply smul_right_injective F hy
      beta_reduce
      rw [smul_deltaQ, ← map_smul]
      simpa only [add_sub_cancel_left] using he.symm
  · apply ((ht.inv hp).smul ((h'.comp p hx').sub (h.comp p hx))).congr_of_eventuallyEq
    filter_upwards [ht.continuousAt.eventually_ne hp] with y hy
    exact ite_eq_right hy

end

/-! ## More on packs -/

lemma cd_pack {b : BField} {w : WField} {h : HField} {x}
    (hb : ContDiffAt ℝ ∞ b x) (hw : ContDiffAt ℝ ∞ w x)
    (hh : ContDiffAt ℝ ∞ h x) : ContDiffAt ℝ ∞ (pack b w h) x := by
  have hd : ContDiffAt ℝ ∞ (bJet b) x :=
    hb.prodMk ((cd_grad hb).prodMk (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hb.pd (m := ∞) j le_rfl).pd i le_rfl))
  exact (hd.prodMk (hh.prodMk (cd_grad hh))).prodMk (hw.prodMk (cd_grad hw))

lemma wave_smul_left (t : ℝ) (B : Mat 4 4) (w : WField) (x) :
    wavePrincipal (t • B) w x = t • wavePrincipal B w x := by
  simp only [wavePrincipal, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma wave_add_left (B C : Mat 4 4) (w : WField) (x) :
    wavePrincipal (B + C) w x = wavePrincipal B w x + wavePrincipal C w x := by
  simp only [wavePrincipal, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma symm_inverse (b : Mat 4 4) (w : WVal) : (inverse b w).IsSymm :=
  (isSymm_metric _).inv

end

/-! ## Indicial calculation

Let f define a characteristic (so B(df,df) = f q) and m ≥ 2.
Consider the residual change on adding f^m ψ. There are three terms:
* original wave principal part applied to f^m ψ;
* change of principal coefficients, applied to new field;
* lower-profile change.

The second factors smoothly through f^m. The third factors through
f^(m−1); the coefficient at f=0 is given by the dependence on ∂w in
the linearization. The first uses that f is characteristic; it gives
a transport term, the only part of the order-(m−1) coefficient at f=0
that uses positive derivatives of ψ.
-/

namespace Indicial

def ind (m : ℕ) (B : Mat 4 4) (f q : V 4 → ℝ) (x : V 4) : ℝ :=
  m * wavePrincipal B f x + m * (m - 1 : ℝ) * q x

def transport (m : ℕ) (B : Mat 4 4) (f q : V 4 → ℝ) (ψ : WField) (x : V 4) : WVal :=
  f x • wavePrincipal B ψ x +
    (2 * (m : ℝ)) • fderiv ℝ ψ x (B *ᵥ grad f x) + ind m B f q x • ψ x

def corr (m : ℕ) (f : V 4 → ℝ) (ψ : WField) : WField :=
  fun x => f x ^ m • ψ x

section

variable {x : V 4} {f q : V 4 → ℝ} {ψ : WField}
  (hf : ContDiffAt ℝ ∞ f x) (hψ : ContDiffAt ℝ ∞ ψ x)
include hf

lemma grad_power (m : ℕ) :
    grad (fun y => f y ^ m) x = (m * f x ^ (m - 1) : ℝ) • grad f x := by
  rw [grad_comp_deriv (f := fun t => t ^ m) (by fun_prop) (di hf), deriv_pow_field]

lemma wave_power {m : ℕ} (hm : 2 ≤ m) {B : Mat 4 4}
    (he : bil B (grad f x) (grad f x) = f x * q x) :
    wavePrincipal B (fun y => f y ^ m) x = f x ^ (m - 1) * ind m B f q x := by
  have hd : deriv (fun t : ℝ => t ^ m) = fun t => (m : ℝ) * t ^ (m - 1) :=
    funext fun _ => deriv_pow_field ..
  rw [wavePrincipal_comp_deriv B (f := fun t => t ^ m)
      (contDiffAt_id.pow m) (hf.of_le (by decide)), hd,
    deriv_const_mul _ (d := fun t : ℝ => t ^ (m - 1)) (by fun_prop), deriv_pow_field, ind]
  beta_reduce
  unfold bil at he
  rw [he]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl, pow_succ, Nat.add_sub_cancel]
  push_cast
  ring

include hψ

lemma cd_corr (m : ℕ) : ContDiffAt ℝ ∞ (corr m f ψ) x :=
  (hf.pow m).smul hψ

lemma cd_transport (m : ℕ) {B : BField} (hB : ContDiffAt ℝ ∞ B x)
    (hq : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (fun y => transport m (B y) f q ψ y) x := by
  unfold transport ind
  have hd := (hψ.fderiv_right (m := ∞) le_rfl).clm_apply (hB.matrix_mulVec (cd_grad hf))
  exact ((hf.smul (hB.wavePrincipal hψ le_rfl)).add (hd.const_smul (2 * (m : ℝ)))).add
    (((contDiffAt_const.mul (hB.wavePrincipal hf le_rfl)).add (contDiffAt_const.mul hq)).smul hψ)

lemma wave_corr {m : ℕ} (hm : 2 ≤ m) {B : Mat 4 4} (hB : B.IsSymm)
    (he : bil B (grad f x) (grad f x) = f x * q x) :
    wavePrincipal B (corr m f ψ) x = f x ^ (m - 1) • transport m B f q ψ x := by
  have hp : f x ^ m = f x ^ (m - 1) * f x := by rw [← pow_succ, Nat.sub_add_cancel]; omega
  unfold corr
  rw [wavePrincipal_smul B hB ((hf.of_le (by decide)).pow m)
      (hψ.of_le (by decide)), wave_power hf hm he, grad_power hf, mulVec_smul, map_smul,
    hp, transport, smul_add, smul_add]
  simp only [smul_smul]
  rw [← mul_assoc 2, mul_comm (2 * (m : ℝ))]

end

def dir (m : ℕ) (f : V 4 → ℝ) (ψ : WField) (x : V 4) : Pack :=
  (0, (f x • ψ x, fun i =>
    f x • grad ψ x i + (m * grad f x i : ℝ) • ψ x))

def normalDir (m : ℕ) (f : V 4 → ℝ) (x : V 4) : WVal →ₗ[ℝ] Pack where
  toFun v := (0, (0, fun i => (m * grad f x i : ℝ) • v))
  map_add' v w := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun i => ?_))
    exact smul_add _ v w
  map_smul' c v := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun i => ?_))
    exact smul_comm _ c v

lemma dir_eq (m : ℕ) {f : V 4 → ℝ} {x} (h : f x = 0) (ψ : WField) :
    dir m f ψ x = normalDir m f x (ψ x) := by
  simp only [dir, h, zero_smul, zero_add]; rfl

lemma cd_dir (m : ℕ) {f : V 4 → ℝ} {ψ : WField} {x}
    (hf : ContDiffAt ℝ ∞ f x) (hψ : ContDiffAt ℝ ∞ ψ x) :
    ContDiffAt ℝ ∞ (dir m f ψ) x :=
  contDiffAt_const.prodMk ((hf.smul hψ).prodMk (contDiffAt_pi.mpr fun i =>
    (hf.smul (contDiffAt_pi.mp (cd_grad hψ) i)).add
      ((contDiffAt_const.mul (contDiffAt_pi.mp (cd_grad hf) i)).smul hψ)))

lemma pack_corr {b : BField} {h : HField} {w ψ : WField} {f : V 4 → ℝ} {x}
    {m : ℕ} (hm : 2 ≤ m) (hf : ContDiffAt ℝ ∞ f x) (hψ : ContDiffAt ℝ ∞ ψ x)
    (hw : ContDiffAt ℝ ∞ w x) :
    pack b w h x + f x ^ (m - 1) • dir m f ψ x =
      pack b (fun y => w y + corr m f ψ y) h x := by
  have hp : f x ^ m = f x ^ (m - 1) * f x := by rw [← pow_succ, Nat.sub_add_cancel]; omega
  rw [pack, pack, grad_add (di hw) (di (cd_corr hf hψ m)), dir]
  unfold corr
  rw [grad_smul (di (hf.pow m)) (di hψ), grad_power hf, hp]
  refine Prod.ext (by simp) (Prod.ext ?_ (funext fun i => ?_))
  · exact congrArg (w x + ·) (mul_smul _ _ _).symm
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul,
      smul_eq_mul]
    rw [mul_comm (m : ℝ) (_ ^ _), mul_assoc]

section

variable [Profile]

def coeff (m : ℕ) (b : BField) (w : WField) (h : HField) (f q : V 4 → ℝ) (x : V 4) :
    WVal →ₗ[ℝ] WVal :=
  ind m (inverse (b x) (w x)) f q x • LinearMap.id +
    (fderiv ℝ low (pack b w h x)).toLinearMap.comp (normalDir m f x)

variable [ProfileAPI]

lemma improve {m : ℕ} (hm : 2 ≤ m) {x} {b w h} {f q : V 4 → ℝ} {ψ : WField}
    (H : ∀ᶠ y in 𝓝 x, FieldsAt b w h y)
    (h0 : f x = 0) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hq : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ q y)
    (he : ∀ᶠ y in 𝓝 x, bil (inverse (b y) (w y)) (grad f y) (grad f y) = f y * q y)
    (hψ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ψ y) :
    ∃ k : WField, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ k y) ∧
      (∀ᶠ y in 𝓝 x, residual b (fun z => w z + corr m f ψ z) h y - residual b w h y =
        f y ^ (m - 1) • k y) ∧
      k x = (2 * (m : ℝ)) • fderiv ℝ ψ x (inverse (b x) (w x) *ᵥ grad f x)
        + coeff m b w h f q x (ψ x) := by
  let w' y := w y + corr m f ψ y
  let B y := inverse (b y) (w y)
  let inv (p : Mat 4 4 × WVal) := inverse p.1 p.2
  let db y := deltaQ inv (b y, w y) (f y ^ m) (0, ψ y)
  let dl y := deltaQ low (pack b w h y) (f y ^ (m - 1)) (dir m f ψ y)
  have step y : (b y, w y) + f y ^ m • ((0, ψ y) : Mat 4 4 × WVal) = (b y, w' y) :=
    Prod.ext (by simp) rfl
  have cw' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w' y := by
    filter_upwards [H, hf, hψ] with y Hy hfy hψy
    exact Hy.cdW.add (cd_corr hfy hψy m)
  have hx := H.self_of_nhds
  have hx' : RegularPair (b x) (w' x) := by
    simpa only [w', corr, h0, zero_pow (show m ≠ 0 by omega), zero_smul, add_zero]
      using hx.reg
  have hr' := (hx.cdB.continuousAt.prodMk_nhds
    cw'.self_of_nhds.continuousAt).eventually (isOpen_reg.mem_nhds hx')
  have H' : ∀ᶠ y in 𝓝 x, FieldsAt b w' h y := by
    filter_upwards [H, cw', hr'] with y Hy hw hr
    exact ⟨hr, Hy.cdB, hw, Hy.cdH⟩
  refine ⟨fun y =>
    transport m (B y) f q ψ y + f y • wavePrincipal (db y) w' y + dl y, ?_, ?_, ?_⟩
  · filter_upwards [H, H', hf, hq, hψ] with y Hy Hy' hfy hqy hψy
    have hb : ContDiffAt ℝ ∞ B y := cd_inverse Hy.cdB Hy.cdW Hy.reg
    have cinv {by' wy} (hr : RegularPair by' wy) :
        ContDiffAt ℝ ∞ inv (by', wy) := cd_inverse contDiffAt_fst contDiffAt_snd hr
    have cdb : ContDiffAt ℝ ∞ db y :=
      cd_deltaQ (Hy.cdB.prodMk Hy.cdW) (hfy.pow m)
        (contDiffAt_const.prodMk hψy) (cinv Hy.reg) (by rw [step]; exact cinv Hy'.reg)
    have cdl : ContDiffAt ℝ ∞ dl y :=
      cd_deltaQ (cd_pack Hy.cdB Hy.cdW Hy.cdH) (hfy.pow _)
        (cd_dir m hfy hψy) (ProfileAPI.cd_low Hy.reg)
        (by rw [pack_corr hm hfy hψy Hy.cdW]; exact ProfileAPI.cd_low Hy'.reg)
    exact ((cd_transport hfy hψy m hb hqy).add
      (hfy.smul (cdb.wavePrincipal Hy'.cdW le_rfl))).add cdl
  · filter_upwards [H, H', hf, hψ, he] with y Hy Hy' hfy hψy hey
    have hp : f y ^ m = f y ^ (m - 1) * f y := by rw [← pow_succ, Nat.sub_add_cancel]; omega
    have hdb : inverse (b y) (w' y) = inverse (b y) (w y) + f y ^ m • db y := by
      dsimp only [db]
      rw [smul_deltaQ, step]
      exact (add_sub_cancel _ _).symm
    have hdl : low (pack b w' h y) = low (pack b w h y) + f y ^ (m - 1) • dl y := by
      dsimp only [dl]
      rw [smul_deltaQ, pack_corr hm hfy hψy Hy.cdW]
      exact (add_sub_cancel _ _).symm
    have hwave : wavePrincipal (inverse (b y) (w y)) w' y =
        wavePrincipal (inverse (b y) (w y)) w y +
        f y ^ (m - 1) • transport m (B y) f q ψ y := by
      dsimp only [w', B]
      rw [wavePrincipal_add _ (Hy.cdW.of_le (by decide))
          ((cd_corr hfy hψy m).of_le (by decide)), wave_corr hfy hψy hm (symm_inverse ..) hey]
    change residual b w' h y - _ = _
    rw [ProfileAPI.wave Hy', ProfileAPI.wave Hy, hdb, hdl,
      wave_add_left, wave_smul_left, hwave, smul_add, smul_add, hp, mul_smul]
    abel
  · have hdl : dl x = fderiv ℝ low (pack b w h x) (normalDir m f x (ψ x)) := by
      dsimp only [dl]
      rw [h0, zero_pow (show m-1 ≠ 0 by omega), deltaQ_zero, dir_eq m h0]
    dsimp only [transport]
    rw [h0, zero_smul, zero_smul, zero_add, add_zero, hdl, add_assoc]
    rfl

end

/-! ### Flat coefficient -/

def quad (σ : ℝ) (x : V 4) := σ * bil (eta 4) x x / 2

lemma cd_quad (σ : ℝ) (x) : ContDiffAt ℝ ∞ (quad σ) x :=
  (contDiffAt_const.mul (contDiffAt_const.bil contDiffAt_id contDiffAt_id)).div_const 2

lemma pd_quad (σ : ℝ) (x : V 4) (j) :
    pd j (quad σ) x = σ * bil (eta 4) (Pi.single j 1) x := by
  have he : quad σ = fun y => (σ / 2) * bil (eta 4) (id y) (id y) :=
    funext fun y => by unfold quad; rw [id_eq]; ring
  rw [he, pd_const_mul, pd_bil (differentiableAt_const (eta 4)) differentiableAt_id
    differentiableAt_id, pd_const, pd_id, id_eq, zero_bil, bil_comm (isSymm_eta 4) x]
  ring

lemma grad_quad (σ : ℝ) (x : V 4) :
    grad (quad σ) x = σ • (eta 4 *ᵥ x) := by
  funext j; rw [grad, pd_quad, bil_single_left]; rfl

lemma raise_quad (σ : ℝ) (x : V 4) :
    eta 4 *ᵥ grad (quad σ) x = σ • x := by
  rw [grad_quad, mulVec_smul, mulVec_mulVec, eta_mul_eta, one_mulVec]

lemma eik_quad (σ : ℝ) (x : V 4) :
    bil (eta 4) (grad (quad σ) x) (grad (quad σ) x) = quad σ x * (2 * σ) := by
  rw [bil, raise_quad, grad_quad, dotProduct_smul, smul_dotProduct,
    dotProduct_comm, quad, bil]
  simp only [smul_eq_mul]
  ring

lemma wave_quad (σ : ℝ) (x : V 4) : wavePrincipal (eta 4) (quad σ) x = 4 * σ := by
  have dd (i j) : pd i (pd j (quad σ)) x = σ * eta 4 j i := by
    have hd : pd j (quad σ) = fun y => σ * bil (eta 4) (Pi.single j 1) (id y) :=
      funext fun y => pd_quad σ y j
    rw [hd, pd_const_mul, pd_bil (differentiableAt_const (eta 4))
      (differentiableAt_const (Pi.single j 1)) differentiableAt_id, pd_const, pd_const,
      zero_bil, bil_zero_left, pd_id, zero_add, zero_add, bil_single]
  have tr (i) : ∑ j, eta 4 i j * eta 4 j i = 1 := by
    rw [← Matrix.mul_apply, eta_mul_eta, Matrix.one_apply_eq]
  simp_rw [wavePrincipal, dd, smul_eq_mul, mul_left_comm _ σ, ← Finset.mul_sum, tr]
  simp [mul_comm]

section

variable {r : V 4 → ℝ} {x : V 4}
    (hrx : r x = 1) (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y)
    (m : ℕ) (e : WVal)
include hrx hs

lemma radial_factor :
    let ψ y := (r y ^ m)⁻¹ • e
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ψ y) ∧ ψ x = e ∧
      fderiv ℝ ψ x x = (-(m : ℝ) * fderiv ℝ r x x) • e := by
  intro ψ
  have hr := hs.self_of_nhds
  have hn := hr.continuousAt.eventually_ne (show r x ≠ 0 by rw [hrx]; exact one_ne_zero)
  have hc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ψ y := by
    filter_upwards [hs, hn] with y h hy
    exact ((h.pow m).inv (pow_ne_zero _ hy)).smul contDiffAt_const
  have hx : ψ x = e := by simp [ψ, hrx]
  refine ⟨hc, hx, ?_⟩
  have he : (fun y => r y ^ m • ψ y) =ᶠ[𝓝 x] fun _ => e := by
    filter_upwards [hn] with y hy
    dsimp only [ψ]
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hy), one_smul]
  have he' : fderiv ℝ (fun y => r y ^ m • ψ y) x x = 0 := by
    rw [he.fderiv_eq]; simp
  rw [fderiv_fun_smul (di (hr.pow m)) (di hc.self_of_nhds),
    fderiv_fun_pow m (di hr), hrx, hx] at he'
  simp only [one_pow, nsmul_eq_mul, mul_one, one_smul, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul] at he'
  rw [neg_mul, neg_smul]
  exact eq_neg_of_add_eq_zero_left he'

end

lemma coeff_flat [Profile] [ProfileAPI] {b w} (hr : RegularPair b w)
    (hb : inverse b w = eta 4) (hw : ∀ d : ℝ, 0 < d → scaleW d w = w)
    (σ : ℝ) (x : V 4) (i : Slot) (e : WVal) (he : ∀ k, grade i < grade k → e k = 0) :
    coeff 2 (fun _ => b) (fun _ => w) (fun _ => 0) (quad σ) (fun _ => 2 * σ) x e i =
      12 * σ * e i := by
  let v : WJet := (0, fun j => ((2 : ℕ) * grad (quad σ) x j : ℝ) • e)
  have hv : fderiv ℝ low (constantPack b w) (normalDir 2 (quad σ) x e) i = 0 :=
    ProfileAPI.triangular hr hw i v fun k hk => ⟨rfl, fun j => by simp [v, he k hk]⟩
  rw [coeff, hb, pack_constant, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Pi.add_apply]
  change ind _ _ _ _ _ * e i + fderiv ℝ low (constantPack b w) _ i = _
  rw [hv, add_zero, ind, wave_quad]
  push_cast
  ring

public theorem makeIndicialAPI [Profile] [ProfileAPI] : IndicialAPI where
  correction {m} hm {x} {b} {w} {h} {f} {q} H h0 hf hq he :=
    ⟨coeff m b w h f q x, fun _ => improve hm H h0 hf hq he⟩
  flat {b} {w} hr hb hw {x} hx {r} hrx hs σ s i hi v := by
    let f := quad σ
    let q (_ : V 4) := 2 * σ
    let e : WVal := Pi.single s 1
    let m := 4 + (grade s).val
    let B : BField := fun _ => b
    let w₀ : WField := fun _ => w
    let W : WField := fun y => w + (f y ^ 2 / r y ^ m) • e
    let ψ y := (r y ^ m)⁻¹ • e
    change fderiv ℝ (residual B W 0 - residual B w₀ 0) x v i =
      4 * σ * (3 - (m : ℝ) * fderiv ℝ r x x) * e i * fderiv ℝ f x v
    obtain ⟨hc, he, hd⟩ := radial_factor hrx hs m e
    have H : ∀ᶠ y in 𝓝 x, FieldsAt B w₀ 0 y :=
      Eventually.of_forall fun _ => ⟨hr, contDiffAt_const, contDiffAt_const, contDiffAt_const⟩
    have hf : f x = 0 := by simp [f, quad, hx]
    have heik (y) : bil (inverse (B y) (w₀ y)) (grad f y) (grad f y) = f y * q y := by
      rw [show inverse (B y) (w₀ y) = eta 4 from hb]; exact eik_quad σ y
    obtain ⟨k, ck, factor, lead⟩ := improve (m := 2) (q := q) (ψ := ψ) le_rfl H hf
      (Eventually.of_forall (cd_quad σ)) (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall heik) hc

    have hR : residual B W 0 - residual B w₀ 0 =ᶠ[𝓝 x] fun y => f y • k y := by
      have hW : W = fun y => w₀ y + corr 2 f ψ y := by
        funext y
        dsimp only [W, w₀, corr, ψ]
        rw [smul_smul, div_eq_mul_inv]
      rw [hW]
      filter_upwards [factor] with y hy
      rw [Pi.sub_apply, hy]
      simp
    have df : DifferentiableAt ℝ f x := di (cd_quad σ x)
    have he' (l) (hl : grade i < grade l) : e l = 0 :=
      Pi.single_eq_of_ne (fun hel => (hi.trans_lt hl).ne (congrArg grade hel.symm)) _
    have hc' : coeff 2 B w₀ 0 f q x e i = 12 * σ * e i :=
      coeff_flat hr hb hw σ x i e he'
    have ha : inverse (B x) (w₀ x) *ᵥ grad f x = σ • x := by
      rw [show inverse (B x) (w₀ x) = eta 4 from hb]; exact raise_quad σ x
    change ψ x = e at he
    change fderiv ℝ ψ x x = _ at hd
    rw [hR.fderiv_eq, fderiv_fun_smul df (di ck.self_of_nhds), hf, zero_smul, zero_add,
      ContinuousLinearMap.smulRight_apply, lead, ha, he, map_smul, hd]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hc']
    push_cast
    ring

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Reduction.Indicial.makeIndicialAPI

end Indicial

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reduction
