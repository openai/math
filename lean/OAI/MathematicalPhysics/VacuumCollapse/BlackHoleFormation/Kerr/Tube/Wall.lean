module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Measure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereDivergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stokes on the tube

The walls carry the measures `r^2 dA dt`, with `r = 2-x` the spatial radius
and `dA` unit-sphere area. Fluxes use the corresponding (unnormalized)
normal covectors `innerN` and `outerN` (the latter includes wall-speed term).

We prove the coordinatewise formula `Good.stokes_pd`, i.e. integrate the
partial derivative of a scalar field. Spatial derivatives use Stokes
on annuli. For the time derivative we swap integration order and use the
exit time on vertical lines. Summation gives `Good.stokes`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set MeasureTheory _root_.Filter SmoothBranching.sph

variable {u : Tube} {T t : ℝ}

@[expose] public section

/-- Outward normal covector at inner wall `x = a`. -/
def innerN (z : V 4) : V 4 := tx 0 (-ang z)

/-- Outward normal covector at outer wall `x = b t`. -/
def outerN (z : V 4) : V 4 := tx (x z) (ang z)

variable {k : WithTop ℕ∞} {z : V 4}

lemma contDiffAt_innerN (hz : x z < 2) : ContDiffAt ℝ k innerN z :=
  contDiffAt_const.tx (contDiffAt_ang hz).neg

lemma contDiffAt_outerN (hz : x z < 2) : ContDiffAt ℝ k outerN z :=
  (contDiffAt_x hz).tx (contDiffAt_ang hz)

end

/-! ## Wall measures -/

private def wallParam (w : ℝ → ℝ) (p : ℝ × sph 2) : V 4 :=
  polar p.1 (w p.1) (incl p.2)

private def wallSource (w : ℝ → ℝ) (T : ℝ) : Measure (ℝ × sph 2) :=
  ((volume.restrict (Icc 0 T)).prod (area 2)).withDensity
    (fun p => ENNReal.ofReal ((2 - w p.1)^2))

private def wall (w : ℝ → ℝ) (T : ℝ) : Measure (V 4) :=
  (wallSource w T).map (wallParam w)

public def innerWall (u : Tube) (T : ℝ) : Measure (V 4) :=
  wall (fun _ => u.a) T

public def outerWall (u : Tube) (T : ℝ) : Measure (V 4) :=
  wall u.b T

private lemma int_prod_compact {f : ℝ × sph 2 → ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) :
    Integrable f ((volume.restrict (Icc 0 T)).prod (area 2)) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

private lemma wall_finite {w : ℝ → ℝ} (hw : Continuous w) :
    IsFiniteMeasure (wall w T) := by
  have : IsFiniteMeasure (wallSource w T) := by
    constructor
    rw [wallSource, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (int_prod_compact ((continuous_const.sub (hw.comp continuous_fst)).pow 2).continuousOn).lintegral_lt_top
  unfold wall
  infer_instance

public instance instInnerFinite (u : Tube) (T : ℝ) : IsFiniteMeasure (u.innerWall T) :=
  wall_finite continuous_const

public instance instOuterFinite (u : Tube) (T : ℝ) : IsFiniteMeasure (u.outerWall T) :=
  wall_finite u.continuous_b

private structure Edge (u : Tube) (T : ℝ) (w : ℝ → ℝ) : Prop extends u.Good T where
  cont : Continuous w
  mem : ∀ ⦃t⦄, t ∈ Icc 0 T → w t ∈ Icc (u.b t) u.a

private lemma Good.innerEdge (h : u.Good T) : Edge u T (fun _ => u.a) :=
  ⟨h, continuous_const, fun _ ht => right_mem_Icc.mpr (h.mono ht).gap.le⟩

private lemma Good.outerEdge (h : u.Good T) : Edge u T u.b :=
  ⟨h, u.continuous_b, fun _ ht => left_mem_Icc.mpr (h.mono ht).gap.le⟩

namespace Edge

variable {w : ℝ → ℝ} (h : Edge u T w)
include h

private lemma wlt (ht : t ∈ Icc 0 T) : w t < 2 := (h.mem ht).2.trans_lt h.toGood.a_lt

private lemma param_cont : Continuous (wallParam w) :=
  continuous_fst.tx ((continuous_const.sub (h.cont.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd))

private lemma param_maps : MapsTo (wallParam w) (Icc 0 T ×ˢ univ) (u.dom T) :=
  fun p hp => u.face_subset hp.1
    ((h.toGood.mono hp.1).polar_mem (h.mem hp.1) (rad_incl p.2))

private lemma ae_mem : ∀ᵐ z ∂wall w T, z ∈ u.dom T ∧ x z = w (z 0) := by
  have hm : MeasurableSet {z | z ∈ u.dom T ∧ x z = w (z 0)} :=
    u.isCompact_dom.measurableSet.inter
      (isClosed_eq continuous_x (h.cont.comp (continuous_apply 0))).measurableSet
  refine (ae_map_iff h.param_cont.measurable.aemeasurable hm).mpr ?_
  unfold wallSource
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  exact ⟨h.param_maps hp, x_polar _ (h.wlt hp.1) (rad_incl p.2)⟩

variable {f : V 4 → ℝ}

private lemma int (hf : ContinuousOn f (u.dom T)) : Integrable f (wall w T) := by
  have := wall_finite (T := T) h.cont
  rw [← Measure.restrict_eq_self_of_ae_mem (h.ae_mem.mono fun _ => And.left)]
  exact hf.integrableOn_compact u.isCompact_dom

-- wall average

private def avg (w : ℝ → ℝ) (f : V 4 → ℝ) (t : ℝ) : ℝ :=
  (2 - w t)^2 * ∫ n, f (wallParam w (t,n)) ∂area 2

private lemma integral (hf : ContinuousOn f (u.dom T)) :
    ∫ z, f z ∂wall w T = ∫ t in Icc 0 T, avg w f t := by
  have hw : Continuous (fun p : ℝ × sph 2 => (2 - w p.1)^2) :=
    (continuous_const.sub (h.cont.comp continuous_fst)).pow _
  have hi := int_prod_compact (hw.continuousOn.mul (hf.comp h.param_cont.continuousOn h.param_maps))
  rw [wall, integral_map h.param_cont.measurable.aemeasurable (h.int hf).aestronglyMeasurable,
    wallSource, integral_withDensity_eq_integral_toReal_smul
      hw.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  refine (integral_prod _ hi).trans ?_
  exact integral_congr_ae (.of_forall fun t =>
    integral_const_mul (μ := area 2) ((2 - w t)^2) (fun n => f (wallParam w (t,n))))

private lemma avg_int (hf : ContinuousOn f (u.dom T)) :
    IntegrableOn (avg w f) (Icc 0 T) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  refine ((continuous_const.sub h.cont).pow 2).continuousOn.mul
    (continuousOn_integral_of_compact_support isCompact_univ ?_ ?_)
  · exact hf.comp h.param_cont.continuousOn h.param_maps
  · exact fun _ _ _ h => (h trivial).elim

end Edge

public lemma Good.ae_innerWall (h : u.Good T) :
    ∀ᵐ z ∂u.innerWall T, z ∈ u.dom T ∧ x z = u.a :=
  h.innerEdge.ae_mem

public lemma Good.ae_outerWall (h : u.Good T) :
    ∀ᵐ z ∂u.outerWall T, z ∈ u.dom T ∧ x z = u.b (z 0) :=
  h.outerEdge.ae_mem

namespace Good

variable (h : u.Good T)
include h

private lemma radial_split {e : ℝ → ℝ} (he : ContinuousOn e (Icc (2-u.a) (2-u.b 0))) :
    ∫ r in (2-u.a)..(2-u.b 0), e r =
      (∫ r in (2-u.a)..(2-u.b T), e r) + ∫ t in Icc 0 T, e (2-u.b t) * u.b t := by
  let R t := 2 - u.b t
  have hl : 2-u.a ≤ R T := sub_le_sub_left h.gap.le _
  have hr : R T ≤ R 0 := sub_le_sub_left (h.b_mono h.tnonneg) _
  have add := intervalIntegral.integral_add_adjacent_intervals
    (ContinuousOn.intervalIntegrable_of_Icc hl (he.mono (Icc_subset_Icc_right hr)))
    (ContinuousOn.intervalIntegrable_of_Icc hr (he.mono (Icc_subset_Icc_left hl)))
    (μ := volume)
  refine add.symm.trans (congrArg (HAdd.hAdd _) ?_)
  have hm : MapsTo R (uIcc 0 T) (Icc (2-u.a) (R 0)) := by
    rw [uIcc_of_le h.tnonneg]
    exact fun _ ht =>
      ⟨sub_le_sub_left (h.mono ht).gap.le _, sub_le_sub_left (h.b_mono ht.1) _⟩
  rw [intervalIntegral.integral_symm,
    ← intervalIntegral.integral_comp_mul_deriv' (f := R)
      (f' := fun t => -u.b t) (fun t _ => (u.hasDerivAt_b t).const_sub 2)
      u.continuous_b.neg.continuousOn (he.mono hm.image_subset),
    intervalIntegral.integral_of_le h.tnonneg, ← integral_Icc_eq_integral_Ioc]
  simp only [Function.comp_apply, mul_neg, integral_neg, neg_neg]
  rfl

private lemma project {g : V 3 → ℝ} (hg : ContinuousOn g (u.shell 0)) :
    ∫ y in u.shell 0, g y =
      (∫ y in u.shell T, g y) + ∫ z, u.b (z 0) * g (sp z) ∂u.outerWall T := by
  let e (r : ℝ) := r^2 • ∫ n, g (r • incl n) ∂area 2
  have ha := sub_nonneg.mpr h.a_lt.le
  have hc : ContinuousOn e (Icc (2-u.a) (2-u.b 0)) := by
    refine (continuous_id.pow 2).continuousOn.smul
      (continuousOn_integral_of_compact_support isCompact_univ
        (hg.comp ((continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn)
          ?_) (fun _ _ _ h => (h trivial).elim))
    intro p hp
    change p.1 • incl p.2 ∈ u.shell 0
    rw [u.mem_shell, rad_smul, rad_incl, mul_one, abs_of_nonneg (ha.trans hp.1.1)]
    exact hp.1
  have ann {t} (ht : t ∈ Icc 0 T) :
      ∫ y in u.shell t, g y = ∫ r in (2-u.a)..(2-u.b t), e r :=
    annulus_integral ha (sub_le_sub_left (h.mono ht).gap.le _)
      ((hg.mono (h.shell_anti ht.1)).integrableOn_compact u.isCompact_shell)
  have hd : MapsTo sp (u.dom T) (u.shell 0) :=
    fun _ hz => h.shell_anti hz.1.1 (u.mem_shell'.mpr hz.2)
  have hd' : ContinuousOn (fun z => u.b (z 0) * g (sp z)) (u.dom T) :=
    (u.continuous_b.comp (continuous_apply 0)).continuousOn.mul (hg.comp continuous_sp.continuousOn hd)
  rw [ann h.zero_mem, ann h.top_mem, h.radial_split hc, outerWall, h.outerEdge.integral hd']
  refine congrArg (HAdd.hAdd _) (integral_congr_ae (.of_forall fun t => ?_))
  simp only [Edge.avg, wallParam, polar_zero, sp_polar, integral_const_mul, e, smul_eq_mul]
  rw [mul_assoc, mul_comm _ (u.b t)]

/-! ## Vertical exit -/

-- time when the moving outer wall reaches y (not stopped at T)

private def leave (u : Tube) (y : V 3) : ℝ :=
  Real.log ((2-rad y)/u.δ)

private def stop (u : Tube) (T : ℝ) (y : V 3) : ℝ := min T (leave u y)

variable {y : V 3}

private lemma leave_pos_arg (hy : y ∈ u.shell 0) :
    0 < (2-rad y)/u.δ :=
  div_pos ((h.b_pos _).trans_le (u.mem_shell'.mp hy).1) h.xpos

private lemma shell_iff (hy : y ∈ u.shell 0) :
    y ∈ u.shell t ↔ t ≤ leave u y := by
  rw [u.mem_shell', mem_Icc, and_iff_left (u.mem_shell'.mp hy).2, b, leave,
    ← (Real.exp_le_exp (x := t)), Real.exp_log (h.leave_pos_arg hy), le_div_iff₀' h.xpos]

private lemma stop_nonneg (hy : y ∈ u.shell 0) : 0 ≤ stop u T y :=
  le_min h.tnonneg ((h.shell_iff hy).mp hy)

private lemma stop_iff (hy : y ∈ u.shell 0) :
    tx t y ∈ u.dom T ↔ t ∈ Icc 0 (stop u T y) := by
  rw [u.tx_dom, h.shell_iff hy, stop, mem_Icc, mem_Icc, le_min_iff, and_assoc]

private lemma stop_cont : ContinuousOn (stop u T) (u.shell 0) :=
  continuousOn_const.inf
    (((continuous_const.sub continuous_rad).div_const _).continuousOn.log
      (fun _ hy => (h.leave_pos_arg hy).ne'))

private lemma stop_top (hy : y ∈ u.shell T) : stop u T y = T :=
  min_eq_left ((h.shell_iff (h.shell_anti h.tnonneg hy)).mp hy)

private lemma stop_wall {z : V 4} (hz : z ∈ u.dom T) (hw : x z = u.b (z 0)) :
    stop u T (sp z) = z 0 := by
  rw [stop, leave, ← x, hw, b, mul_div_cancel_left₀ _ h.xpos.ne', Real.log_exp,
    min_eq_right hz.1.2]

private lemma vertical {g : V 4 → ℝ} (hg : Integrable g (u.bulk T)) :
    ∫ z, g z ∂u.bulk T =
      ∫ y in u.shell 0, ∫ t in Icc 0 (stop u T y), g (tx t y) := by
  let B := u.band.indicator (g ∘ txCLE 3)
  rw [u.integral_bulk hg]
  simp_rw [← u.integral_band_slice]
  change ∫ t in Icc 0 T, ∫ y, B (t,y) = _
  rw [integral_integral_swap (f := fun t y => B (t,y)) (u.integrable_band hg),
    ← integral_indicator u.isCompact_shell.measurableSet]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change ∫ t in Icc 0 T, B (t,y) = _
  by_cases hy : y ∈ u.shell 0
  · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Icc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have hiff : t ∈ Icc 0 (stop u T y) ↔ t ∈ Icc 0 T ∧ (t,y) ∈ u.band :=
      (h.stop_iff hy).symm.trans u.tx_dom
    by_cases ht : t ∈ Icc 0 T
    · rw [indicator_of_mem ht]
      by_cases hb : (t,y) ∈ u.band
      · rw [indicator_of_mem (hiff.mpr ⟨ht,hb⟩)]
        exact indicator_of_mem hb _
      · rw [indicator_of_notMem (mt (fun h => (hiff.mp h).2) hb)]
        exact indicator_of_notMem hb _
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt (fun h => (hiff.mp h).1) ht)]
  · rw [indicator_of_notMem hy]
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ))
      (f := fun t => B (t,y)) (s := Icc 0 T)
      (fun t ht => indicator_of_notMem
        (show (t,y) ∉ u.band from fun hb => hy (h.shell_anti ht.1 hb)) _)).trans (integral_zero _ _)

/-! ## Time component -/

variable {f : V 4 → ℝ}

omit h in
private lemma pd_cont (hf : ∀ z ∈ u.dom T, ContDiffAt ℝ 1 f z) (i : Fin 4) :
    ContinuousOn (pd i f) (u.dom T) :=
  fun z hz => (((hf z hz).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).continuousWithinAt

private lemma time_pd (hf : ∀ z ∈ u.dom T, ContDiffAt ℝ 1 f z) :
    ∫ z, pd 0 f z ∂u.bulk T =
      ((∫ z, f z ∂u.slice T) + ∫ z, x z * f z ∂u.outerWall T) -
      ∫ z, f z ∂u.slice 0 := by
  have hc : ContinuousOn f (u.dom T) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  let g (y : V 3) := f (tx (stop u T y) y)
  have hg : ContinuousOn g (u.shell 0) :=
    hc.comp (h.stop_cont.tx continuousOn_id) fun y hy =>
      (h.stop_iff hy).mpr (right_mem_Icc.mpr (h.stop_nonneg hy))
  have h0 : ContinuousOn (fun y => f (tx 0 y)) (u.shell 0) :=
    hc.comp (continuous_const.tx continuous_id).continuousOn
      fun _ hy => u.tx_dom.mpr ⟨h.zero_mem, hy⟩
  rw [h.vertical (u.integrable_bulk (pd_cont hf 0)), u.integral_slice, u.integral_slice]
  trans ∫ y in u.shell 0, g y - f (tx 0 y)
  · refine setIntegral_congr_fun u.isCompact_shell.measurableSet fun y hy => ?_
    have hm : MapsTo (fun t => tx t y) (uIcc 0 (stop u T y)) (u.dom T) := by
      rw [uIcc_of_le (h.stop_nonneg hy)]
      exact fun _ ht => (h.stop_iff hy).mpr ht
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (h.stop_nonneg hy)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (tx t y))
      (fun _ ht => hasDerivAt_tx_left ((hf _ (hm ht)).differentiableAt one_ne_zero))
      (((pd_cont hf 0).comp (continuous_id.tx continuous_const).continuousOn hm).intervalIntegrable)
  rw [integral_sub (hg.integrableOn_compact u.isCompact_shell)
      (h0.integrableOn_compact u.isCompact_shell), h.project hg]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · exact setIntegral_congr_fun u.isCompact_shell.measurableSet
      fun y hy => congrArg (fun t => f (tx t y)) (h.stop_top hy)
  · refine integral_congr_ae ?_
    filter_upwards [h.ae_outerWall] with z hz
    dsimp only [g]
    rw [h.stop_wall hz.1 hz.2, tx_sp, hz.2]

/-! ## Spatial components -/

omit h in
private lemma radial_avg (w : ℝ → ℝ) (ht : w t < 2) (i : Fin 3) :
    Edge.avg w (fun z => ang z i * f z) t =
      (2-w t)^2 • ∫ n, incl n i • f (tx t ((2-w t) • incl n)) ∂area 2 := by
  rw [Edge.avg, smul_eq_mul]
  refine congrArg (HMul.hMul _) (integral_congr_ae (.of_forall fun n => ?_))
  dsimp only
  rw [wallParam, ang_polar _ ht (rad_incl n)]
  rfl

private lemma space_pd (hf : ∀ z ∈ u.dom T, ContDiffAt ℝ 1 f z) (i : Fin 3) :
    ∫ z, pd i.succ f z ∂u.bulk T =
      (∫ z, ang z i * f z ∂u.outerWall T) - ∫ z, ang z i * f z ∂u.innerWall T := by
  have hc : ContinuousOn (fun z => ang z i * f z) (u.dom T) :=
    fun z hz => (((continuous_apply i).continuousAt.comp
      (differentiableAt_ang (h.x_lt hz)).continuousAt).mul (hf z hz).continuousAt).continuousWithinAt
  rw [u.integral_bulk (u.integrable_bulk (pd_cont hf _)),
    innerWall, outerWall, h.outerEdge.integral hc, h.innerEdge.integral hc,
    ← integral_sub (h.outerEdge.avg_int hc) (h.innerEdge.avg_int hc)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [u.integral_slice, radial_avg _ (h.outerEdge.wlt ht), radial_avg _ (h.innerEdge.wlt ht)]
  have ht' (y) (hy : y ∈ u.shell t) := hf _ (u.tx_dom.mpr ⟨ht,hy⟩)
  refine Eq.trans ?_ (annulus_partial (f := fun y => f (tx t y))
    (sub_nonneg.mpr h.a_lt.le) (sub_le_sub_left (h.mono ht).gap.le _)
    (fun y hy => (ht' y hy).comp y (contDiffAt_const.tx contDiffAt_id)) i)
  exact setIntegral_congr_fun u.isCompact_shell.measurableSet
    fun y hy => (pd_tx_right ((ht' y hy).differentiableAt one_ne_zero) i).symm

/-! ## Stokes -/

/-- Integrate a coordinate derivative. -/
public lemma stokes_pd (hf : ∀ z ∈ u.dom T, ContDiffAt ℝ 1 f z) (i : Fin 4) :
    ∫ z, pd i f z ∂u.bulk T =
      (if i = 0 then (∫ z, f z ∂u.slice T) - ∫ z, f z ∂u.slice 0 else 0) +
      (∫ z, innerN z i * f z ∂u.innerWall T) +
      (∫ z, outerN z i * f z ∂u.outerWall T) := by
  induction i using Fin.cases with
  | zero =>
    rw [h.time_pd hf, ite_eq_left rfl]
    simp only [innerN, outerN, tx_zero, zero_mul, integral_zero, add_zero]
    exact add_sub_right_comm _ _ _
  | succ i =>
    rw [h.space_pd hf, ite_eq_right i.succ_ne_zero, zero_add]
    simp only [innerN, outerN, tx_succ, Pi.neg_apply, neg_mul, integral_neg]
    rw [sub_eq_neg_add]

/-- Coordinate Stokes formula. -/
public lemma stokes {J : V 4 → V 4} (hJ : ∀ z ∈ u.dom T, ContDiffAt ℝ 1 J z) :
    ∫ z, ∑ i, pd i J z i ∂u.bulk T =
      ((∫ z, J z 0 ∂u.slice T) - ∫ z, J z 0 ∂u.slice 0) +
      (∫ z, innerN z ⬝ᵥ J z ∂u.innerWall T) +
      (∫ z, outerN z ⬝ᵥ J z ∂u.outerWall T) := by
  let g i z := J z i
  have hg i z hz : ContDiffAt ℝ 1 (g i) z := contDiffAt_pi.mp (hJ z hz) i
  have hng {N : V 4 → V 4} (hN : ∀ {z}, x z < 2 → ContDiffAt ℝ 1 N z) i :
      ContinuousOn (fun z => N z i * g i z) (u.dom T) :=
    fun z hz => ((contDiffAt_pi.mp (hN (h.x_lt hz)) i).mul (hg i z hz)).continuousAt.continuousWithinAt
  trans ∫ z, ∑ i, pd i (g i) z ∂u.bulk T
  · refine integral_congr_ae (u.ae_bulk.mono fun z hz => Finset.sum_congr rfl fun i _ => ?_)
    change _ = fderiv ℝ (fun z => J z i) z _
    rw [fderiv_apply ((hJ z hz).differentiableAt one_ne_zero)]
    rfl
  rw [integral_finsetSum _ (fun i _ => u.integrable_bulk (pd_cont (hg i) i))]
  simp_rw [fun i => h.stokes_pd (hg i) i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  refine congrArg₂ (· + ·) (congrArg (HAdd.hAdd _) ?_) ?_
  · exact (integral_finsetSum _ (fun i _ => h.innerEdge.int (hng contDiffAt_innerN i))).symm
  · exact (integral_finsetSum _ (fun i _ => h.outerEdge.int (hng contDiffAt_outerN i))).symm

end Good

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube
