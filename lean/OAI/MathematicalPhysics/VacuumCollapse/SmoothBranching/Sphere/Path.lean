module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasTransfer
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Lab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Momentum integrals and arc transport

Provider of `PlayAPI`. Transport in a spherical panel also treated with
both radial coordinates varying in the metric.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Path

set_option autoImplicit false
noncomputable section
section
open Sphere.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory Bichar Render.Gas
open scoped Real

section
open SmoothBranching.Extensions
open scoped RealArith

/-! ## Change of variables from ambient momenta -/

section

variable (A : Mat 4 4) (q σ : ℝ)

/-- Momentum coordinates `tx c w`, `c > 0`, `w` angular. -/
def polar (v : V 3) := v 0 • momentum A q σ (sp v)

theorem polar_tx (c w) : polar A q σ (tx c w) = c • momentum A q σ w := by
  simp [polar]

/-- Derivative of a scaled arc covector in panel coordinates. -/
theorem jet_cov {q c : ℝ → ℝ} {w : ℝ → V 2} {t a b : ℝ} {u : V 2}
    (hq : HasDerivAt q a t) (hc : HasDerivAt c b t) (hw : HasDerivAt w u t) :
    HasDerivAt (fun s => c s • arcCov (q s) (w s))
      (pack4
        (c t * (a - w t ⬝ᵥ u) + b * (q t - (w t ⬝ᵥ w t) / 2))
        (-b) (c t • u + b • w t)) t := by
  have d := hc.smul ((hq.sub ((hw.dotProduct hw).div_const 2)).pack4
    (hasDerivAt_const t (-1)) hw)
  rw [smul_pack4, smul_pack4, add_pack4, dotProduct_comm u,
    add_self_div_two, mul_zero, zero_add, mul_neg_one] at d
  exact d

-- Triangular map gives spatial part in panel.

def triangular (c : ℝ) (w : V 2) : Mat 3 3 :=
  !![-1, 0, 0; w 0, c, 0; w 1, 0, c]

theorem triangular_det (c w) : (triangular c w).det = -(c^2) := by
  rw [triangular, det_fin_three]
  simp [sq]

theorem triangular_mul (c w) (v : V 3) :
    triangular c w *ᵥ v = tx (-v 0) (c • sp v + v 0 • w) := by
  ext i
  fin_cases i <;> simp [triangular, mulVec, dotProduct, Fin.sum_univ_succ, tx, sp,
    add_comm, _root_.mul_comm]
  rw [_root_.mul_comm (w 1), add_comm]; rfl

end

section

variable {G A : Mat 4 4} {q r σ : ℝ}
variable (h : View G A q r σ)
include h

theorem polar_diff (x) : DifferentiableAt ℝ (polar A q σ) x := by
  apply ContDiffAt.differentiableAt_one
  exact (contDiffAt_pi.mp contDiffAt_id 0).smul (cd_momentum contDiffAt_const h.det
    contDiffAt_const contDiffAt_const contDiffAt_id.sp)

theorem polar_vec (x v : V 3) :
    let c := x 0; let w := sp x; let m := tx (q + (w ⬝ᵥ w) / 2) w
    let D := triangular c w *ᵥ v
    fderiv ℝ (polar A q σ) x v = sp (outCov A σ (tx (-(m ⬝ᵥ D)) D)) := by
  intro c w m D
  let X (t : ℝ) := x + t • v
  have e0 : X 0 = x := by simp [X]
  have d : HasDerivAt X v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have d₁ := pathDiff (polar_diff h (X 0)) d
  rw [e0] at d₁
  apply d₁.unique
  have d₂ := jet_cov (hasDerivAt_const _ q) (hasDerivAt_pi.mp d 0) d.sp
  simp only [e0] at d₂
  have e : tx (-(m ⬝ᵥ D)) D = pack4
      (c * (0 - w ⬝ᵥ sp v) + v 0 * (q - (w ⬝ᵥ w)/2)) (-v 0) (c • sp v + v 0 • w) := by
    dsimp only [D, m]
    rw [triangular_mul, dot_tx, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, pack4]
    congr 1
    ring
  rw [e]
  have er y : polar A q σ y =
      sp (outCov A σ (y 0 • arcCov q (sp y))) := by rw [outCov_smul, sp_smul]; rfl
  simp only [er]
  exact ((matCL 4 4 A⁻¹ᵀ).hasFDerivAt.comp_hasDerivAt 0 d₂ |>.const_smul (-σ)).sp

def price (A : Mat 4 4) (q σ : ℝ) (w : V 2) : ℝ :=
  |A.det|⁻¹ * (σ * (A *ᵥ arcVel q w) 0)

theorem polar_det (c w) :
    |(fderiv ℝ (polar A q σ) (tx c w)).det| = c^2 * price A q σ w := by
  let m := tx (q + (w ⬝ᵥ w)/2) w
  rw [momentum_det h.det (σ := -σ) (by rw [neg_mul_neg, h.sign]) m (triangular c w) _,
    triangular_det]
  · change |A.det⁻¹ * (-σ * (A *ᵥ arcVel q w) 0) * -(c^2)| = _
    rw [neg_mul, mul_neg A.det⁻¹, neg_mul_neg, abs_mul, abs_mul, abs_inv, abs_of_pos (h.arc_pos w),
      abs_of_nonneg (sq_nonneg c), _root_.mul_comm]
    rfl
  · intro v; rw [polar_vec h, sp_tx]; rfl

theorem volume_view : √(-G.det) = r^2 * |A.det|⁻¹ := by
  have e := congrArg det h.eqn
  rw [det_pull, det_smul, det_baseMat, Fintype.card_fin] at e
  rw [← div_eq_mul_inv, eq_div_iff (abs_ne_zero.mpr h.det), ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul' _ (sq_nonneg A.det), neg_mul, _root_.mul_comm, e,
    mul_neg_one, neg_neg, show r^4 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]

theorem polar_price (w) :
    price A q σ w • pull (tensorBare G (momentum A q σ w)) A =
      r⁻¹ • vecMulVec (arcCov q w) (arcCov q w) := by
  rw [tensorBare, smul_pull, pull_vecMulVec, h.wav_momentum, transpose_outCov _ _ h.det,
    vecMulVec_smul, smul_vecMulVec, smul_smul (-σ), neg_mul_neg, h.sign, one_smul, smul_smul]
  congr 1
  rw [← div_eq_mul_inv, div_eq_iff (mul_pos (volume_pos h.sliced) (neg_pos.mpr
    (aff_neg h.sliced (h.momentum_ne w)))).ne',
    h.aff_momentum, volume_view h, price]
  have := h.pos.ne'
  field_simp

def region := {v : V 3 | 0 < v 0}

omit h in theorem region_meas : MeasurableSet region :=
  measurableSet_lt measurable_const (measurable_pi_apply 0)

theorem polar_inj : InjOn (polar A q σ) region := by
  intro u hu v hv e
  change 0 < u 0 at hu
  change 0 < v 0 at hv
  rw [← tx_sp u, ← tx_sp v, h.c_eq hu.le hv.le e, h.w_eq hu hv e]

theorem polar_ae : ∀ᵐ p, p ∈ polar A q σ '' region := by
  apply ae_iff.mpr
  refine measure_mono_null ?_ (volume.addHaar_submodule (ℝ ∙ pole A σ) ?_)
  · intro p hp
    by_cases e : p = 0
    · exact e ▸ Submodule.zero_mem _
    rcases h.rays e with ⟨c,hc,w,rfl⟩|⟨c,_,rfl⟩
    · exact False.elim <| hp ⟨tx c w, hc, polar_tx ..⟩
    · exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
  · intro e
    have f := finrank_span_singleton (K := ℝ) h.pole_ne
    rw [e, finrank_top, Module.finrank_fin_fun] at f
    contradiction

omit h in theorem volume_region :
    MeasurePreserving (txCLE 2)
      ((volume.restrict (Ioi 0)).prod volume) (volume.restrict region) := by
  have f : MeasurePreserving (txCLE 2).symm volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (2+1) => ℝ) 0
  have g : MeasurePreserving (txCLE 2) volume volume :=
    .symm (txCLE 2).symm.toHomeomorph.toMeasurableEquiv f
  have a := g.restrict_preimage region_meas
  have e : txCLE 2 ⁻¹' region = Ioi 0 ×ˢ univ := by
    ext; rw [mem_prod, and_iff_left (mem_univ _)]; rfl
  rw [e, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at a
  exact a

theorem polar_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} {g : V 2 → E} (hf : Integrable f)
    (hg : ∀ w, ∫ c in Ioi (0:ℝ), c^2 • price A q σ w •
      f (c • momentum A q σ w) = g w) :
    Integrable g ∧ ∫ p, f p = ∫ w, g w := by
  let F u := |(fderiv ℝ (polar A q σ) u).det| • f (polar A q σ u)
  obtain ⟨hi, he⟩ : IntegrableOn F region volume ∧ ∫ p, f p = ∫ u in region, F u :=
    integrate_change (f := f) region_meas (fun u _ => polar_diff h u) (polar_inj h) (polar_ae h) hf
  have hj := (volume_region.integrable_comp hi.1).mpr hi
  have eg : g = fun w => ∫ c in Ioi (0:ℝ), F (tx c w) := by
    funext w
    simp only [F, polar_det h, polar_tx, ← smul_smul, hg]
  rw [eg, he, ← volume_region.integral_comp (txCLE 2).toHomeomorph.measurableEmbedding]
  exact ⟨hj.integral_prod_right, integral_prod_symm _ hj⟩

variable {B : V 3 → ℝ} (hb : Homo (-4) B) (hc : ∀ p, p ≠ 0 → ContinuousAt B p)
include hb hc

theorem arc_tensor :
    Integrable (arcKernel A q σ B) ∧
    pull (tensor G B) A = r⁻¹ • ∫ w, arcKernel A q σ B w := by
  let f p := pull (B p • tensorKernel G p) A
  have hf : Integrable f := integrable_pull A (integrable_tensorKernel h.sliced hc)
  have hg (w) : ∫ c in Ioi (0:ℝ), c^2 • price A q σ w • f (c • momentum A q σ w) =
      r⁻¹ • arcKernel A q σ B w := by
    dsimp only [f]
    rw [radial_pull_tensor _ hb (h.momentum_ne w) h.det, polar_price h, smul_comm, arcKernel]
  obtain ⟨hi, he⟩ := polar_change h hf hg
  rw [integral_smul] at he
  rw [tensor, pull_integral h.det]
  refine ⟨?_, he⟩
  change Integrable (r⁻¹ • arcKernel A q σ B) at hi
  simpa only [smul_inv_smul₀ h.pos.ne'] using hi.smul r

/-! ## Integrability along individual meridians

Compactify at the missed ray by replacing arc covector by `z⁻²` times it.
-/

def signal (A : Mat 4 4) (σ : ℝ) (B : V 3 → ℝ) (k : V 4) :=
  B (sp (outCov A σ k)) • vecMulVec k k

omit hb in
theorem cont_signal {k} (hn : sp (outCov A σ k) ≠ 0) :
    ContinuousAt (signal A σ B) k :=
  ((hc _ hn).comp (f := fun k => sp (outCov A σ k)) (cd_outCov (n := 0) contDiffAt_const h.det contDiffAt_const
    contDiffAt_id).sp.continuousAt).smul
    (cd_vecMulVec (n := 0) contDiffAt_id contDiffAt_id).continuousAt

omit h hb hc in
theorem cw (θ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (polarW θ) :=
  (matCL 2 2 (SO.rot2 θ)).contDiff.comp contDiff_ax

omit hb in
theorem cont_slice (θ) : Continuous (polarKernel A q σ B θ) := by
  refine continuous_iff_continuousAt.mpr fun z => continuousAt_id.smul ?_
  exact (cont_signal h hc (h.momentum_ne _)).comp (f := fun z => arcCov q (polarW θ z)) (cd_arcCov (n := 0) contDiffAt_const
    (cw θ).contDiffAt).continuousAt

def compactify (q θ t : ℝ) : V 4 :=
  pack4 (t^2*q - 1/2) (-t^2) (polarW θ t)

omit h hb hc in
theorem compactify_eq (θ) {t : ℝ} (ht : t ≠ 0) :
    compactify q θ t = t^2 • arcCov q (polarW θ t⁻¹) := by
  rw [arcCov, smul_pack4, dot_polarW, compactify, polarW, polarW,
    ← mulVec_smul, smul_ax, show t^2*t⁻¹=t by field_simp, mul_neg_one]
  congr 1
  field_simp

omit hb in
theorem cont_compactify (θ) : Continuous (signal A σ B ∘ compactify q θ) := by
  have d : ContDiff ℝ 0 (compactify q θ) :=
    (((contDiff_id.pow 2).mul contDiff_const).sub contDiff_const).pack4
      (contDiff_id.pow 2).neg (cw θ)
  refine continuous_iff_continuousAt.mpr fun t =>
    (cont_signal h hc ?_).comp d.continuous.continuousAt
  by_cases e : t = 0
  · have r : compactify q θ 0 = (1/2:ℝ) • poleCov := by
      simp [compactify, polarW, poleCov, smul_pack4]
    rw [e, r, outCov_smul, sp_smul]
    exact smul_ne_zero (by norm_num) h.pole_ne
  · rw [compactify_eq _ e, outCov_smul, sp_smul]
    exact smul_ne_zero (pow_ne_zero _ e) (h.momentum_ne _)

omit hc in
theorem compact_slice (θ) {z : ℝ} (hz : z ≠ 0) :
    polarKernel A q σ B θ z =
      (z^3)⁻¹ • signal A σ B (compactify q θ z⁻¹) := by
  have p : 0 < z⁻¹^2 := sq_pos_of_ne_zero (inv_ne_zero hz)
  rw [compactify_eq _ (inv_ne_zero hz), inv_inv, signal, outCov_smul, sp_smul,
    ← momentum, hb p (h.momentum_ne _), _root_.zpow_neg, zpow_ofNat, smul_vecMulVec,
    vecMulVec_smul, polarKernel, arcKernel]
  simp only [smul_smul]
  congr 1
  field_simp

theorem slice (θ) : IntegrableOn (polarKernel A q σ B θ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  have c := cont_slice h hc θ
  refine (c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ?_
  obtain ⟨C, hC⟩ := isCompact_Icc (a := 0) (b := 1) |>.exists_bound_of_continuousOn
    (cont_compactify h hc θ).continuousOn
  apply ((integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) zero_lt_one).mul_const C).mono'
    c.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have p : 0 < z := lt_trans zero_lt_one hz
  rw [compact_slice h hb θ p.ne', norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    Real.rpow_neg p.le, Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_left
    (hC z⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ hz.le⟩) (by positivity)

end

/-! ## Polar coordinates -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem to_polar_real {f : ℝ × ℝ → E} (hf : Integrable f) :
    let μ := (volume.restrict (Ioi 0)).prod (volume.restrict (Ioc (-π) π))
    let g (p : ℝ × ℝ) := p.1 • f (polarCoord.symm p)
    Integrable g μ ∧ ∫ p, g p ∂μ = ∫ p, f p := by
  have e : (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (-π) π)) =
      volume.restrict polarCoord.target := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [e]
  refine ⟨?_, integral_comp_polarCoord_symm f⟩
  have ms := polarCoord.open_target.measurableSet
  refine ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms (fun p _ =>
    (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn f).mp hf.integrableOn).congr_fun ?_ ms
  intro p hp
  beta_reduce
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]

theorem to_polar {f : V 2 → E} (hf : Integrable f) :
    let μ := (volume.restrict (Ioi 0)).prod (volume.restrict (Ioc (-π) π))
    let g (p : ℝ × ℝ) := p.1 • f (polarW p.2 p.1)
    Integrable g μ ∧ ∫ w, f w = ∫ p, g p ∂μ := by
  intro μ g
  let e : ℝ × ℝ ≃ᵐ V 2 := MeasurableEquiv.finTwoArrow.symm
  have m : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have eg : g = fun p => p.1 • (f ∘ e) (polarCoord.symm p) := by
    funext p
    suffices a : polarW p.2 p.1 = e (polarCoord.symm p) by rw [Function.comp_apply, ← a]
    ext i
    fin_cases i
    · exact (polarW_zero_slot ..).trans (_root_.mul_comm _ _)
    · exact (polarW_one_slot ..).trans (_root_.mul_comm _ _)
  rw [eg, ← m.integral_comp']
  obtain ⟨h,e⟩ := to_polar_real ((m.integrable_comp hf.1).mpr hf)
  exact ⟨h,e.symm⟩

end

theorem polar_facts {G A q r σ} {B : V 3 → ℝ}
    (h : View G A q r σ) (hb : Homo (-4) B) (hc : ∀ p, p ≠ 0 → ContinuousAt B p) :
    PolarFacts G A q r σ B := by
  obtain ⟨i,e⟩ := arc_tensor h hb hc
  obtain ⟨j,f⟩ := to_polar i
  refine ⟨i, e, ?_, slice h hb hc, ?_, ?_⟩
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact j.swap
  · rw [e, f, integral_prod_symm _ j]; rfl
  · rw [e, f, integral_prod _ j]; rfl

/-! ## Hamilton equations in spherical chart coordinates -/

variable {q : ℝ × ℝ → ℝ} {x : V 4}

theorem line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

def model (q : ℝ × ℝ → ℝ) : Met := fun z =>
  pull (baseMat (q (head2 z))) (SO.zoom (tail2 z))

theorem model_eq (hx : tail2 x = 0) :
    model q x = baseMat (q (head2 x)) := by rw [model, hx, SO.zoom_zero, pull_one]

theorem cd_model {n : ℕ∞ω} (hq : ContDiffAt ℝ n q (head2 x)) :
    ContDiffAt ℝ n (model q) x :=
  (contDiff_baseMat.contDiffAt.comp x (hq.comp x contDiff_head2.contDiffAt)).pull
    ((SO.contDiff_zoom.comp contDiff_tail2).contDiffAt)

theorem dq_split (t w : ℝ × ℝ) :
    fderiv ℝ q t w = w.1 * fderiv ℝ q t (1,0) + w.2 * Pulse.dy q t := by
  have e : w = w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [e, map_add, map_smul, map_smul]
  rfl

variable {z : ℝ → V 4} {τ : ℝ}

theorem d_c {v} (dz : HasDerivAt z v τ) (hx : tail2 (z τ) = 0) :
    HasDerivAt (fun t => SO.c (tail2 (z t))) 0 τ := by
  have d := pathDiff SO.contDiff_c.contDiffAt.differentiableAt_one dz.tail2
  rwa [SO.fderiv_c, hx, zero_dotProduct, mul_zero] at d

theorem d_zoom {v} (dz : HasDerivAt z v τ) (hx : tail2 (z τ) = 0) (u : V 4) :
    HasDerivAt (fun t => SO.zoom (tail2 (z t)) *ᵥ u) 0 τ := by
  induction u using pack4_cases with
  | _ a b w =>
    simp only [SO.zoom_mulVec]
    simpa using (hasDerivAt_const τ a).pack4 (hasDerivAt_const τ b) ((d_c dz hx).smul_const w)

theorem d_model (hq : ContDiffAt ℝ 1 q (head2 x)) (hx : tail2 x = 0)
    (v u r : V 4) :
    bil (fderiv ℝ (model q) x v) u r =
      2 * fderiv ℝ q (head2 x) (head2 v) * u 0 * r 0 := by
  let z (t : ℝ) := x + t • v
  have dz : HasDerivAt z v 0 := line x v
  have e : z 0 = x := by simp [z]
  rw [← e] at hx hq ⊢
  have d := (pathDiff (cd_model hq).differentiableAt_one dz).bil
    (hasDerivAt_const 0 u) (hasDerivAt_const 0 r)
  rw [bil_zero_left, bil_zero_right, add_zero, add_zero] at d
  apply d.unique
  induction u using pack4_cases with | _ a b w =>
  induction r using pack4_cases with | _ c f s =>
  simp only [model, bil_pull, SO.zoom_mulVec, bil_baseMat, pack4_zero]
  have dq := pathDiff (c := fun t => head2 (z t)) hq.differentiableAt_one dz.head2
  have dc := d_c dz hx
  have d₁ := (((dq.const_mul 2).mul_const a).mul_const c).sub_const (a*f)
  have d₂ := (dc.smul_const w).dotProduct (dc.smul_const s)
  simpa only [zero_smul, zero_dotProduct, dotProduct_zero, add_zero] using!
    (d₁.sub_const (b*c)).add d₂

/-- The equations in panel coordinates (centered). `a` is the velocity
of the first panel coordinate. `c` scales the arc covector. -/
structure Step (q : ℝ × ℝ → ℝ) (z : ℝ → V 4) (w : ℝ → V 2) (c : ℝ → ℝ)
    (a τ : ℝ) : Prop where
  center : tail2 (z τ) = 0
  pos : 0 < c τ
  dz : HasDerivAt z (a • arcVel (q (head2 (z τ))) (w τ)) τ
  dw : HasDerivAt w ((a * Pulse.dy q (head2 (z τ))) • w τ) τ
  dc : HasDerivAt c (-(a * Pulse.dy q (head2 (z τ))) * c τ) τ

def phase (q : ℝ × ℝ → ℝ) (z : V 4) (w : V 2) (c : ℝ) : V 4 :=
  (SO.zoom (tail2 z))ᵀ *ᵥ (c • arcCov (q (head2 z)) w)

theorem phase_eq (hx : tail2 x = 0) (w c) :
    phase q x w c = c • arcCov (q (head2 x)) w := by
  rw [phase, hx, SO.zoom_zero, transpose_one, one_mulVec]

variable {w : ℝ → V 2} {c : ℝ → ℝ} {a : ℝ}

section

variable (h : Step q z w c a τ) (hq : ContDiffAt ℝ 1 q (head2 (z τ)))
include h

theorem Step.raise :
    (model q (z τ))⁻¹ *ᵥ phase q (z τ) (w τ) (c τ) =
      c τ • arcVel (q (head2 (z τ))) (w τ) := by
  rw [model_eq h.center, phase_eq h.center, mulVec_smul, raise_arcCov]

include hq

theorem Step.d_cov :
    let x := head2 (z τ)
    HasDerivAt (fun t => c t • arcCov (q (head2 (z t))) (w t))
      ((a*c τ) • pack4 (fderiv ℝ q x (1,0)) (Pulse.dy q x) 0) τ := by
  dsimp
  have d := jet_cov (pathDiff (c := fun t => head2 (z t)) hq.differentiableAt_one h.dz.head2) h.dc h.dw
  rw [arcVel, smul_pack4, head2_pack4, dq_split, dotProduct_smul, smul_eq_mul, smul_smul] at d
  rw [smul_pack4, smul_zero]
  convert d using 2
  · ring
  · ring
  · rw [← add_smul, neg_mul, _root_.mul_comm _ (c τ), add_neg_cancel, zero_smul]

theorem Step.d_phase (v : V 4) :
    HasDerivAt (fun t => phase q (z t) (w t) (c t) ⬝ᵥ v)
      (a * c τ * fderiv ℝ q (head2 (z τ)) (head2 v)) τ := by
  have d := (h.d_cov hq).dotProduct (d_zoom h.dz h.center v)
  simp only [phase, mulVec_transpose, ← dotProduct_mulVec]
  rw [dotProduct_zero, add_zero, h.center, SO.zoom_zero, one_mulVec,
    smul_dotProduct, smul_eq_mul] at d
  induction v using pack4_cases with | _ r s u =>
  rw [head2_pack4, dq_split]
  rw [dot_pack4, zero_dotProduct, add_zero, _root_.mul_comm _ r, _root_.mul_comm _ s] at d
  exact d

theorem Step.model_ham :
    HamAt (model q) z (fun t => phase q (z t) (w t) (c t)) (a/c τ) τ where
  dx := by rw [h.raise, smul_smul, div_mul_cancel₀ _ h.pos.ne']; exact h.dz
  dk v := by
    rw [h.raise, d_model hq h.center, Pi.smul_apply, arcVel, pack4_zero, smul_eq_mul, mul_one]
    convert h.d_phase hq v using 1
    have := h.pos.ne'
    field_simp

end

/-! ## Frames displayed as germs -/

def field (P : Panel) (g : SO) (z : V 4) :=
  P.frame (head2 z) (g * SO.r (tail2 z))

theorem field_center (P : Panel) (g t) :
    field P g (center4 t) = P.frame t g := by simp [field]

variable {P : Panel} {g : SO}

theorem cd_field {n : ℕ∞ω} {t} (h : P.RegularAt (n+1) t g) :
    ContDiffAt ℝ n (field P g) (center4 t) :=
  Panel.contDiffAt_frame (by simpa using h.smooth)
    contDiff_head2.contDiffAt (Panel.contDiff_section g).contDiffAt

theorem ev_jac {t} (h : P.RegularAt 1 t g) :
    ∀ᶠ z in 𝓝 (center4 t), jacmat (P.map g) z = field P g z * SO.zoom (tail2 z) := by
  have f : Tendsto (fun z => (head2 z, SO.param g (tail2 z))) (𝓝 (center4 t))
      (𝓝 (t, SO.ang g)) := by
    have c := (contDiff_head2 (k := 0)).prodMk ((SO.contDiff_param g).comp contDiff_tail2)
    simpa [Function.comp_def] using c.continuous.continuousAt (x := center4 t) |>.tendsto
  exact (f.eventually (h.smooth.eventually (by decide))).mono fun _ h' =>
    Panel.jacmat_map h'.differentiableAt_one

variable {t : ℝ × ℝ} {G : Met} {σ : ℝ}

/-- Local panel displaying a spherical representative of a conformal geometry. -/
structure Surface (P : Panel) (g : SO) (q : ℝ × ℝ → ℝ) (G : Met) (σ : ℝ)
    (t : ℝ × ℝ) : Prop where
  regular : P.RegularAt 2 t g
  cd_q : ContDiffAt ℝ 1 q t
  metric : ContDiffAt ℝ 1 G (P.atFrame t g)
  chart : ∀ᶠ z in 𝓝 (center4 t), ∃ r, View (G (P.map g z)) (field P g z) (q (head2 z)) r σ

namespace Surface

def factor (P : Panel) (g : SO) (G : Met) (z : V 4) :=
  pull (G (P.map g z)) (field P g z) 2 2

variable (v : Surface P g q G σ t)
include v

theorem views : ∀ᶠ z in 𝓝 (center4 t),
    View (G (P.map g z)) (field P g z) (q (head2 z)) (factor P g G z) σ := by
  filter_upwards [v.chart] with z h
  obtain ⟨r,v⟩ := h
  rw [factor, v.eqn]
  have b : baseMat (q (head2 z)) 2 2 = 1 := rfl
  rwa [Matrix.smul_apply, b, smul_eq_mul, mul_one]

theorem link : ∀ᶠ z in 𝓝 (center4 t),
    pull (G (P.map g z)) (jacmat (P.map g) z) = factor P g G z • model q z := by
  filter_upwards [v.views, ev_jac (v.regular.of_le (by decide))] with z hv hj
  rw [hj, pull_mul, hv.eqn, smul_pull, model]

theorem cd_factor : ContDiffAt ℝ 1 (factor P g G) (center4 t) := by
  have a : ContDiffAt ℝ 1 G (P.map g (center4 t)) := by simpa using v.metric
  have d := (a.comp _ (v.regular.of_le (by decide)).map).pull (cd_field v.regular)
  exact contDiffAt_matrix.mp d 2 2

theorem sliced : ∀ᶠ x in 𝓝 (P.atFrame t g), Sliced (G x) := by
  rw [← P.map_center4, ← (v.regular.diffeo (by decide)).nhds, eventually_map]
  exact v.views.mono fun _ hv => hv.sliced

end Surface

/-! ## From steps to Cartesian drift -/

structure Drift (G : Met) (X : ℝ → V 4) (p : ℝ → V 3) (b τ : ℝ) : Prop where
  metric : DifferentiableAt ℝ G (X τ)
  sliced : ∀ᶠ x in 𝓝 (X τ), Sliced (G x)
  ne : p τ ≠ 0
  dx : HasDerivAt X (b • tang (G (X τ)) (p τ)) τ
  dp : HasDerivAt p (b • force G (X τ) (p τ)) τ

section

def wave (P : Panel) (g : SO) (q : ℝ × ℝ → ℝ) (σ : ℝ) (z : V 4) (w : V 2) (c : ℝ) :=
  c • outCov (field P g z) σ (arcCov (q (head2 z)) w)

variable (v : Surface P g q G σ t)
include v

theorem cd_wave (w c) :
    ContDiffAt ℝ 1 (fun p => wave P g q σ p.1 p.2.1 p.2.2) (center4 t, w, c) := by
  refine contDiffAt_snd.snd.smul (cd_outCov
    ((cd_field v.regular).comp (center4 t,w,c) (f := Prod.fst) contDiffAt_fst) ?_ contDiffAt_const
    (cd_arcCov ?_ contDiffAt_snd.fst))
  · simpa [Function.comp_def, field_center] using v.regular.det
  · exact ContDiffAt.comp (g := q) (f := fun p => head2 p.1) (center4 t,w,c) (by simpa using v.cd_q) contDiffAt_fst.head2

variable (h : Step q z w c a τ) (e : z τ = center4 t)
include h e

theorem map_ham :
    HamAt G (fun s => P.map g (z s)) (fun s => wave P g q σ (z s) (w s) (c s))
      (a / c τ * -σ * Surface.factor P g G (z τ)) τ := by
  have d : ContDiffAt ℝ 1 q (head2 (z τ)) := by simpa [e] using v.cd_q
  have u := v.views.self_of_nhds
  have det : (jacmat (P.map g) (z τ)).det ≠ 0 := e.symm ▸ v.regular.det
  rw [← e] at u
  refine ((h.model_ham d).sign (σ := -σ) (by rw [neg_mul_neg, u.sign])).map ?_
    (e.symm ▸ v.regular.map)
    (e.symm ▸ v.cd_factor.differentiableAt_one)
    u.pos.ne' ?_ (cd_model d).differentiableAt_one u.sliced.toLorentz det
    (by rw [e]; exact v.link) ?_ ?_
  · rw [mulVec_smul, h.raise, smul_smul, bil_smul_left, bil_smul_right,
      model_eq h.center, arcVel, bil_baseMat]
    ring
  · rw [e, Panel.map_center4]
    exact v.metric.differentiableAt_one
  · exact DifferentiableAt.comp τ (f := fun s => (z s, w s, c s))
      (g := fun p => wave P g q σ p.1 p.2.1 p.2.2)
      (by rw [e]; exact (cd_wave v _ _).differentiableAt_one)
      (h.dz.differentiableAt.prodMk (h.dw.differentiableAt.prodMk h.dc.differentiableAt))
  · have l : Tendsto z (𝓝 τ) (𝓝 (center4 t)) := e ▸ h.dz.continuousAt
    filter_upwards [l.eventually v.views,
      l.eventually (ev_jac (v.regular.of_le (by decide)))] with s hv hj
    rw [wave, hj, transpose_mul, ← mulVec_mulVec, mulVec_smul,
      transpose_outCov _ _ hv.det, smul_comm _ (-σ), mulVec_smul, phase]

/-- A step gives the physical geodesic equations, clock velocity determined
directly from the panel frame. -/
theorem Step.drift :
    Drift G (fun s => P.map g (z s))
      (fun s => c s • momentum (field P g (z s)) (q (head2 (z s))) σ (w s))
      (a * (P.frame t g *ᵥ arcVel (q t) (w τ)) 0) τ := by
  let p := c τ • momentum (field P g (z τ)) (q (head2 (z τ))) σ (w τ)
  have d : DifferentiableAt ℝ G (P.map g (z τ)) := by
    rw [e, Panel.map_center4]; exact v.metric.differentiableAt_one
  have s : ∀ᶠ x in 𝓝 (P.map g (z τ)), Sliced (G x) := by
    rw [e, Panel.map_center4]; exact v.sliced
  have u := v.views.self_of_nhds
  rw [← e] at u
  have n : p ≠ 0 := smul_ne_zero h.pos.ne' (u.momentum_ne _)
  have wv : wave P g q σ (z τ) (w τ) (c τ) = wav (G (P.map g (z τ))) p := by
    unfold p
    rw [wav_smul _ _ h.pos.le, u.wav_momentum]; rfl
  have speed :
      a / c τ * -σ * Surface.factor P g G (z τ) * aff (G (P.map g (z τ))) p =
      a * (P.frame t g *ᵥ arcVel (q t) (w τ)) 0 := by
    unfold p
    rw [aff_smul _ _ h.pos.le, u.aff_momentum]
    have hr := u.pos.ne'
    have hd := h.pos.ne'
    field_simp
    rw [sq, u.sign, e, field_center, head2_center4, mul_one]
  have ht := map_ham v h e
  rw [← speed]
  exact ⟨d, s, n, ht.tangent s n wv, ht.force_ray d s n wv⟩

end

namespace Drift

variable {X : ℝ → V 4} {p : ℝ → V 3} {b : ℝ} (d : Drift G X p b τ)
include d

theorem congr {Y r} (e : Y =ᶠ[𝓝 τ] X) (f : r =ᶠ[𝓝 τ] p) : Drift G Y r b τ where
  metric := by rw [e.eq_of_nhds]; exact d.metric
  sliced := by rw [e.eq_of_nhds]; exact d.sliced
  ne := by rw [f.eq_of_nhds]; exact d.ne
  dx := by rw [e.eq_of_nhds, f.eq_of_nhds]; exact d.dx.congr_of_eventuallyEq e
  dp := by rw [e.eq_of_nhds, f.eq_of_nhds]; exact d.dp.congr_of_eventuallyEq f

theorem gas {B} (h : DifferentiableAt ℝ (Function.uncurry B) (X τ, p τ)) :
    HasDerivAt (fun s => B (X s) (p s)) (b * liouville G B (X τ) (p τ)) τ :=
  path_liouville h d.dx d.dp

variable (hx : X τ ≠ 0)
include hx

theorem physical {U} (h : DifferentiableAt ℝ (Function.uncurry U) (X τ, dir (p τ)))
    (ht : transport G U (X τ) (dir (p τ)) = 0) :
    HasDerivAt (fun s => phys U (X s) (p s)) 0 τ := by
  have m := liouville_phys d.metric d.sliced hx d.ne h
  conv_rhs at m => rw [phys, ht, zero_div]
  have g : DifferentiableAt ℝ (Function.uncurry (phys U)) (X τ, p τ) :=
    differentiableAt_promote (k := 2) hx d.ne h
  simpa only [eq_zero_of_ne_zero_of_mul_left_eq_zero (rad_pos_iff.mpr hx).ne' m, mul_zero]
    using d.gas g

theorem dp_scaled :
    HasDerivAt p ((b / rad (X τ)) • push (G (X τ)) (jet G (X τ)) (p τ)) τ := by
  rw [push_jet d.metric d.sliced d.ne, smul_smul, div_mul_cancel₀ _ (rad_pos_iff.mpr hx).ne']
  exact d.dp

theorem normalized :
    HasDerivAt (fun s => (X s, dir (p s)))
      ((b / rad (X τ)) • (rad (X τ) • tang (G (X τ)) (dir (p τ)),
        turn (G (X τ)) (jet G (X τ)) (dir (p τ)))) τ := by
  have g := pathDiff (contDiffAt_dir d.ne).differentiableAt_one (d.dp_scaled hx)
  rw [map_smul, fderiv_dir_push _ _ d.ne] at g
  rw [tang_dir, Prod.smul_mk, smul_smul, div_mul_cancel₀ _ (rad_pos_iff.mpr hx).ne']
  exact d.dx.prodMk g

theorem radial {u v : ℝ} (dx : HasDerivAt X (u • X τ) τ) (dp : HasDerivAt p (v • p τ) τ) :
    (b / rad (X τ)) * rate (G (X τ)) (jet G (X τ)) (dir (X τ)) (dir (p τ)) =
      2 * u + 4 * v := by
  have x : (b / rad (X τ)) * (dir (X τ) ⬝ᵥ tang (G (X τ)) (p τ)) = u := by
    rw [div_mul_eq_mul_div, ← smul_eq_mul, ← dotProduct_smul,
      d.dx.unique dx, dotProduct_smul, dir, smul_dotProduct, ← rad_sq, smul_eq_mul, smul_eq_mul]
    have := (rad_pos_iff.mpr hx).ne'
    field_simp

  have y : (b / rad (X τ)) * gain (G (X τ)) (jet G (X τ)) (p τ) = v := by
    rw [gain, ← mul_div_assoc, ← smul_eq_mul, ← dotProduct_smul,
      (d.dp_scaled hx).unique dp, dotProduct_smul, ← rad_sq, smul_eq_mul,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (rad_pos_iff.mpr d.ne).ne')]
  rw [rate_dir, rate, ← x, ← y]
  ring

end Drift

/-! ## Changing to a rotating frame along a meridian -/

open SO Real

def stereo (s : ℝ) : V 2 := ax (2 * sin s / (1 + cos s))

theorem stereo_zero : stereo 0 = 0 := by simp [stereo]

theorem d_ax {z : ℝ → ℝ} {b} (h : HasDerivAt z b τ) :
    HasDerivAt (fun s => ax (z s)) (ax b) τ := by
  simpa only [Function.comp_def, axL_apply] using axL.hasFDerivAt.comp_hasDerivAt τ h

theorem stereo_deriv {s} (h : 1 + cos s ≠ 0) :
    HasDerivAt stereo (ax (2 / (1 + cos s))) s := by
  unfold stereo
  apply d_ax
  convert! ((hasDerivAt_sin s).const_mul 2).div ((hasDerivAt_cos s).const_add 1) h using 1
  field_simp
  rarith [sin_sq_add_cos_sq s]

theorem proj_arc (s) : SO.proj 1 (ang (arc s)) = stereo s := by
  rw [SO.proj, val_one, transpose_one, one_mulVec, sph.proj, sph.denom,
    show sph.sign true = 1 by rfl, one_mul, stereo]
  have e : (fun i : Fin 2 => ang (arc s) i.castSucc) = ax (sin s) := by
    ext i; fin_cases i <;> rfl
  rw [e, smul_ax, smul_ax]
  change ax (2*((1+cos s)⁻¹ * sin s)) = _
  rw [div_eq_mul_inv, _root_.mul_comm _ (sin s), ← _root_.mul_assoc]

theorem dot_arc (s) : ang 1 ⬝ᵥ ang (arc s) = cos s := by
  rw [ang_one, single_dotProduct, one_mul]
  rfl

theorem stereo_ang {s} (h : 1 + cos s ≠ 0) : param 1 (stereo s) = ang (arc s) := by
  rw [← proj_arc]
  apply param_proj _ (rad_ang _)
  rwa [dot_arc]

theorem stereo_arc {s} (h : 1 + cos s ≠ 0) : SO.r (stereo s) = arc s := by
  have de := pathDiff (contDiff_param 1).contDiffAt.differentiableAt_one (stereo_deriv h)
  have ec := dot_ang_param 1 (stereo s)
  rw [stereo_ang h, dot_arc] at ec
  have one : SO.c (stereo s) * (2 / (1 + cos s)) = 1 := by field_simp; rarith [ec]
  rw [fderiv_param, one_mul, up_ax, smul_smul, one, one_smul] at de
  apply eq_of_ang_col (by simpa [param] using stereo_ang h)
  apply de.unique
  have d := hasDerivAt_ang_arc 1 s
  simp only [one_mul] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [(continuousAt_const.add continuous_cos.continuousAt).eventually_ne h] with s h
  exact stereo_ang h

theorem spin_bridge (g : SO) {u : ℝ → ℝ} {b} (h : HasDerivAt u b τ) :
    ∃ ξ, ξ τ = 0 ∧ HasDerivAt ξ (ax b) τ ∧
      ∀ᶠ s in 𝓝 τ, g * arc (u τ) * SO.r (ξ s) = g * arc (u s) := by
  have p : 1 + cos (u τ - u τ) ≠ 0 := by norm_num
  refine ⟨fun s => stereo (u s - u τ), by simp [stereo_zero], ?_, ?_⟩
  · have d := (stereo_deriv p).scomp τ (h.sub_const (u τ))
    norm_num [smul_ax] at d
    exact d
  · have a := (h.sub_const (u τ)).continuousAt
    filter_upwards [(continuousAt_const.add (continuous_cos.continuousAt.comp a)).eventually_ne p] with s hs
    rw [stereo_arc hs, _root_.mul_assoc, ← arc_add, add_sub_cancel]

end

/-! ## Similarity velocities, rates, and reduction -/

open SO Real

variable {P : Panel} {q : ℝ → ℝ} {σ : ℝ} {G : Met}

theorem surface {t : ℝ × ℝ} (h : P.Station q σ G t.2) (g : SO) :
    Surface P g (q ∘ Prod.snd) G σ t where
  regular := h.regular t.1 g
  cd_q := h.cd_q.comp t contDiffAt_snd
  metric := h.metric t.1 g
  chart := by
    have d := (contDiff_head2 (k := 0)).snd.continuous.continuousAt (x := center4 t)
    exact (d.eventually h.chart).mono fun z hz => hz (head2 z).1 _

theorem dy_only {t : ℝ × ℝ} (hq : ContDiffAt ℝ 1 q t.2) :
    Pulse.dy (q ∘ Prod.snd) t = deriv q t.2 := by
  rw [Pulse.dy, fderiv_comp t hq.differentiableAt_one differentiableAt_snd,
    fderiv_snd]
  rfl

def scal (τ k s : ℝ) := exp (-(k * (s-τ)))

theorem scal_self (τ k) : scal τ k τ = 1 := by simp [scal]

theorem scal_deriv (τ k) : HasDerivAt (scal τ k) (-k) τ := by
  simpa using! (((hasDerivAt_id' τ).sub_const τ).const_mul k).neg.exp

variable {y u z : ℝ → ℝ} {a τ : ℝ}

section

variable (ad : Panel.Advects q y u z τ a) (st : P.Station q σ G (y τ))
variable {s : ℝ → ℝ} (ds : HasDerivAt s a τ) (g : SO)
include ad st ds

theorem arc_drift :
    let t h := (s h, y h)
    let R h := g * arc (u h)
    Drift G (fun h => P.atFrame (t h) (R h))
      (fun h => scal τ (a * deriv q (y τ)) h •
        momentum (P.frame (t h) (R h)) (q (y h)) σ (ax (z h)))
      (a * (P.frame (t τ) (R τ) *ᵥ arcVel (q (y τ)) (ax (z τ))) 0) τ := by
  intro t R
  obtain ⟨ξ, eq, dξ, e⟩ := spin_bridge g ad.du
  let x h := pack4 (s h) (y h) (ξ h)
  have ex : x τ = center4 (t τ) := by simp [x, eq, center4, t]
  have v : Surface P (R τ) (q ∘ Prod.snd) G σ (t τ) := surface st _
  have dy : Pulse.dy (q ∘ Prod.snd) (head2 (x τ)) = deriv q (y τ) := by
    rw [ex, head2_center4]
    exact dy_only st.cd_q
  have step : Step (q ∘ Prod.snd) x (fun h => ax (z h)) (scal τ (a*deriv q (y τ))) a τ := by
    refine ⟨by rw [ex, tail2_center4], exp_pos _, ?_, ?_, ?_⟩
    · rw [arcVel, dot_ax, ax_zero, ← sq, smul_pack4, mul_one, smul_ax]
      exact ds.pack4 ad.dy dξ
    · rw [dy, smul_ax]
      exact d_ax ad.dz
    · rw [dy, scal_self, mul_one]
      exact scal_deriv ..
  apply (step.drift v ex).congr
  · filter_upwards [e] with h eh
    simp [x, Panel.map_pack4, R, eh, t]
  · filter_upwards [e] with h eh
    simp [x, field, R, eh, t]

theorem ev_regular :
    ∀ᶠ h in 𝓝 τ, P.RegularAt 1 (s h, y h) (g * arc (u h)) := by
  have c := ds.continuousAt.prodMk ad.dy.continuousAt
  have r : ContinuousAt (fun h => g * arc (u h)) τ :=
    continuousAt_const.mul (continuous_arc.continuousAt.comp ad.du.continuousAt)
  have f := c.prodMk (continuous_ang.continuousAt.comp r)
  filter_upwards [f.eventually ((st.regular _ _).smooth.eventually (by decide)),
      ad.dy.continuousAt.eventually st.chart] with h cd view
  obtain ⟨_,v⟩ := view (s h) (g * arc (u h))
  exact ⟨cd.of_le (by decide), v.det⟩

end

theorem fixed_rate {t : ℝ × ℝ} (st : P.Station q σ G t.2) (hq : q t.2 = 0) (g : SO) :
    let x := P.atFrame t g
    let k := P.rayDir q σ t g 0
    P.speed q t g 0 * rate (G x) (jet G x) (dir x) k / 2 = 1 - 2 * deriv q t.2 := by
  have ad : Panel.Advects q (fun _ => t.2) (fun _ => 0) (fun _ => 0) 0 1 := by
    constructor <;> simp [hq, hasDerivAt_const]
  let X (h : ℝ) := P.atFrame (t.1 + h, t.2) g
  let K := deriv q t.2
  let p (h : ℝ) := scal 0 K h • momentum (P.frame (t.1 + h, t.2) g) (q t.2) σ (ax 0)
  have reg : P.RegularAt 1 t g := (st.regular _ _).of_le (by decide)
  have d : Drift G X p ((P.frame t g *ᵥ arcVel (q t.2) (ax 0)) 0) 0 := by
    simpa only [arc_zero, mul_one, one_mul, add_zero] using!
      arc_drift ad st ((hasDerivAt_id' (0:ℝ)).const_add t.1) g
  have x0 : X 0 = P.atFrame t g := by simp [X]
  have p0 : p 0 = momentum (P.frame t g) (q t.2) σ (ax 0) := by simp [p, scal_self]
  have ex h : X h = exp (-h) • X 0 := by rw [x0]; exact st.similar ..
  have ep h : p h = exp ((1-K)*h) • p 0 := by
    rw [p0]
    unfold p
    rw [st.similar.frame reg, momentum_scale, smul_smul, scal, sub_zero,
      Real.exp_neg h, inv_inv, ← Real.exp_add]
    congr 2
    ring
  have dx : HasDerivAt X ((-1:ℝ) • X 0) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall ex)
    simpa only [Pi.neg_apply, neg_zero, exp_zero, one_mul] using!
      (hasDerivAt_id' (0:ℝ)).neg.exp.smul_const (X 0)
  have dp : HasDerivAt p ((1-K) • p 0) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall ep)
    simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul (1-K)).exp.smul_const (p 0)
  have j := d.radial (by rw [x0]; exact st.ne _ g) dx dp
  rw [x0,p0] at j
  simp only [Panel.speed, Panel.rayDir, j]
  dsimp only [K]
  ring

private theorem undo (U : V 4 → V 3 → ℝ) (x : V 4) (p : V 3) {c : ℝ} (hc : 0 < c) :
    c^4 * phys U x (c • p) = phys U x p := by
  rw [phys, phys, dir_smul hc, rad_smul, abs_of_pos hc, mul_pow]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

private theorem reduced_rate {s j F : ℝ → ℝ}
    (ds : HasDerivAt s a τ) (dj : HasDerivAt j 0 τ) (df : HasDerivAt F 0 τ) :
    let H h := exp (s h)^2 * j h^4 * F h
    HasDerivAt H (a * 2 * H τ) τ := by
  convert! ((ds.exp.pow 2).mul (dj.pow 4)).mul df using 1
  simp
  ring

theorem api : PlayAPI where
  polar := polar_facts
  rate_zero := fixed_rate
  path {P q σ G y u z τ a s} ad st ds g := by
    have d := arc_drift ad st ds g
    have e := d.normalized (st.ne _ _)
    have p (k h) : 0 < scal τ k h := exp_pos _
    simp only [dir_smul (p _ _), mul_div_assoc] at e
    exact e
  reduced_deriv {P q σ G y u z τ a U g} ad st css := by
    intro R x k H hd ht
    let s h := a * (h - τ)
    let t h := (s h, y h)
    have ds : HasDerivAt s a τ := by
      simpa using! ((hasDerivAt_id' τ).sub_const τ).const_mul a
    have st0 : s τ = 0 := by simp [s]
    let X h := P.atFrame (t h) (R h)
    let c := scal τ (a * deriv q (y τ))
    let p h := momentum (P.frame (t h) (R h)) (q (y h)) σ (ax (z h))
    let F h := phys U (X h) (c h • p h)
    have d : HasDerivAt F 0 τ := by
      apply (arc_drift ad st ds g).physical (st.ne _ _)
      · beta_reduce; rw [st0, scal_self, one_smul]; exact hd
      · beta_reduce; rw [st0, scal_self, one_smul]; exact ht
    have j : HasDerivAt (fun h => z h * c h) 0 τ := by
      have m := ad.dz.mul (scal_deriv τ (a * deriv q (y τ)))
      rw [scal_self, mul_one, mul_neg, _root_.mul_comm _ (z τ), add_neg_cancel] at m
      exact m
    have e : H =ᶠ[𝓝 τ] fun h => exp (s h)^2 * (z h * c h)^4 * F h := by
      filter_upwards [ev_regular ad st ds g] with h reg
      have l : H h = z h^4 * (exp (s h)^2 * phys U (X h) (p h)) :=
        st.similar.reduced reg css q σ _
      rw [l, ← undo U _ _ (c := c h) (exp_pos _)]
      unfold F
      ring
    rw [e.eq_of_nhds]
    exact (reduced_rate ds j d).congr_of_eventuallyEq e

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Path.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Path
