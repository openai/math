module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.PoseRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.WGeoCuspGauss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveAngle
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Resolving cusps on the screen

ADS hstable: vertical motion Hessian and torch. Gaussian marginal formulas
needed at a crossing or in the equatorial cusp. First we set up a simple way
to pass to limits in integrals involving absolute values, using Schwartz
bounds (`Wisp.limit`).

A screen density with Gaussian limit (`Scarf`) thus automatically
handles one or two integrations against absolute value. For two
densities each limiting to a translation derivative, or a twice
translated density against a base density, the value in the limit
is particularly simple (`pair`, `pole`): the two translations
differentiate |.| twice. With a single density we get the radial
cusp profile and its variation (error function).

We produce `Scarf`s via approximations, in Schwartz seminorms
(`Mist`), by explicit Gaussian states, taking care also of the
negligible minority ruling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.Puff

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow

open ZoomCalc Pack Mem WGeo
open Filter Topology MeasureTheory
open scoped ComplexConjugate

abbrev Plane := Fin 2 → ℝ

section
open Ultra
variable [Zoom]

def feather (y : Y) : K := 1 + max |y 0| |y 1|

/-- A density with rapid decay (no derivative estimates required). -/
structure Wisp (f : Y → KC) : Prop extends IntegrableZ f volumeZ where
  rapid (n : ℕ) (y : Y) : Limited (feather y ^ n * (f y).abs)

private theorem feather_reads {y : Y} {x : Hy Plane} (h : Reads y x) :
    Reads (feather y) (1 + ‖x‖) := by
  apply Reads.add Reads.one
  refine ((h.apply 0).abs.max (h.apply 1).abs).congr (.of_forall ?_)
  intro
  apply le_antisymm
  · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact le_max_left ..
    · exact le_max_right ..

private theorem Wisp.cap {f : Y → KC} (h : Wisp f)
    {g : Hy (Plane → ℂ)} (a : ModelsOn f g Set.univ) (b : ReadableSupport Y g)
    (c : Ev (Continuous g ∧ HasCompactSupport g)) (n : ℕ) :
    ∃ C : ℝ, Ev (∀ x, (1 + ‖x‖)^n * ‖g x‖ ≤ C) := by
  obtain ⟨x, hx⟩ : ∃ x : Hy Plane, Ev (∀ y,
      (1 + ‖y‖)^n * ‖g y‖ ≤ (1 + ‖x‖)^n * ‖g x‖) := by
    refine (ev_exists (P := fun x => ∀ y, (1 + ‖y‖)^n * ‖g y‖ ≤
      (1 + ‖x‖)^n * ‖g x‖)).mp ?_
    refine c.mono fun ⟨cg, sg⟩ =>
      Continuous.exists_forall_ge_of_hasCompactSupport (by fun_prop) ?_
    exact HasCompactSupport.mul_left (f := fun y => (1 + ‖y‖)^n) sg.norm
  by_cases e : Ev (g x = 0)
  · exact ⟨0, (e.and hx).mono fun ⟨h, k⟩ => by simpa [h] using k⟩
  obtain ⟨y, hy⟩ := b x (ev_not.mpr e)
  obtain ⟨r, hr⟩ := h.rapid n y

  have t := hr.tendsto (((feather_reads hy).pow n).mul (a trivial hy).norm)
  have k : Ev ((1 + ‖x‖)^n * ‖g x‖ < r+1) :=
    t.eventually (gt_mem_nhds (lt_add_one r))
  exact ⟨_, (hx.and k).mono fun ⟨h, k⟩ y => (h y).trans k.le⟩

private def swa (x : Plane) : ℝ := ((1 + ‖x‖)^3)⁻¹

omit [Zoom] in
private theorem swa_int : Integrable swa := by
  refine (integrable_one_add_norm (r := (3 : ℕ)) (by simp [Plane]; norm_num)).congr ?_
  exact .of_forall fun x => by simp only [swa, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖),
    Real.rpow_natCast]

omit [Zoom] in
private theorem swa_le {f : Plane → ℂ} {C : ℝ}
    (h : ∀ x, (1 + ‖x‖)^3 * ‖f x‖ ≤ C) (x : Plane) :
    ‖f x‖ ≤ C * swa x :=
  (le_mul_inv_iff₀' (by positivity)).mpr (h x)

omit [Zoom] in
private theorem swa_cap {f : Plane → ℂ} {C : ℝ}
    (h : ∀ x, (1 + ‖x‖)^3 * ‖f x‖ ≤ C) :
    ‖∫ x, f x‖ ≤ C * ∫ x, swa x := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (swa_int.const_mul C) (.of_forall (swa_le h))

variable [RenderIntegrationTheory]

theorem Wisp.bound {f : Y → KC} (h : Wisp f) : Limited (∫ᶻ y, f y) := by
  obtain ⟨g, a, b, c⟩ := continuous_readableSupport h.toIntegrableZ
  have i : Ev (Integrable g) :=
    c.mono fun ⟨h, k⟩ => h.integrable_of_hasCompactSupport k
  obtain ⟨C, hC⟩ := h.cap a b c 3
  obtain ⟨x, -, k⟩ := (reads_volumeZ_pi a b i).exists_shadow_mem
    (isCompact_closedBall (0 : ℂ) (C * ∫ y, swa y))
    (hC.mono fun hx => by simpa using swa_cap hx)
  exact k.limited

theorem Wisp.limit {f : Y → KC} (h : Wisp f) {F : Plane → ℂ} (cF : Continuous F)
    (sh : ∀ y x, Shadows y x → Shadows (f y) (F x)) :
    Shadows (∫ᶻ y, f y) (∫ x, F x) := by
  obtain ⟨g, a, b, c⟩ := continuous_readableSupport h.toIntegrableZ
  have i : Ev (Integrable g) :=
    c.mono fun ⟨h, k⟩ => h.integrable_of_hasCompactSupport k
  apply (reads_volumeZ_pi a b i).shadows_iff.mpr
  obtain ⟨C, hC⟩ := h.cap a b c 4
  have u (x : Plane) : (1 + ‖x‖)^4 * ‖F x‖ ≤ C := by
    have k : Reads (fun j => K.real (x j)) x := fun j => Reads.real _
    have l := (sh _ _ k.shadow_const).tendsto (a trivial k)
    exact le_of_tendsto (l.norm.const_mul _) (hC.mono fun h => h x)
  have iF : Integrable F :=
    (swa_int.const_mul C).mono' cF.aestronglyMeasurable (.of_forall (swa_le fun x =>
      le_trans (by gcongr; simp; decide) (u x)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, m⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (∫ x, swa x) < ε := by
    have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    have := t.mul_const (∫ x, swa x)
    rw [zero_mul] at this
    exact ((eventually_mem_nhdsWithin).and (this.eventually (gt_mem_nhds hε))).exists

  suffices Ev (∀ x, (1 + ‖x‖)^3 * ‖g x - F x‖ ≤ δ) from
    (this.and i).mono fun ⟨h, hg⟩ => by
      rw [dist_eq_norm, ← integral_sub hg iF]
      exact (swa_cap (f := fun x => g x - F x) h).trans_lt m
  apply ev_forall.mpr
  intro x
  by_contra e
  have r := ev_not.mpr e
  have ex : Ev (‖x‖ ≤ (C+C)/δ) := by
    refine (r.and hC).mono fun ⟨h, k⟩ => (le_div_iff₀ hδ).mpr ?_
    calc
      _ ≤ (1 + ‖x‖) * ((1 + ‖x‖)^3 * ‖g x - F x‖) := by
        gcongr
        · simp
        · exact le_of_not_ge h
      _ = (1 + ‖x‖)^4 * ‖g x - F x‖ := by ring
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity))
        (by rw [mul_add]; exact add_le_add (k x) (u x))
  obtain ⟨y, hy⟩ : ∃ y : Y, Reads y x := exists_reading_iff.mpr
    ((Moderate.const ((C+C)/δ)).of_bound
      (.of_abs_le (ex.mono fun h => (by simpa using h.trans (le_abs_self _)))))
  obtain ⟨z, -, hz⟩ := hy.exists_shadow_mem
    (isCompact_closedBall 0 _) (ex.mono fun h => by simpa using h)
  have lx := hz.tendsto hy
  have l := ((lx.norm.const_add 1).pow 3).mul
    (((sh _ _ hz).tendsto (a trivial hy)).sub (cF.tendsto _ |>.comp lx)).norm
  rw [sub_self, norm_zero, mul_zero] at l
  exact e (l.eventually (ge_mem_nhds hδ))

end

/-! ## Absolute-value kernels -/

open Real

/-- Variance parameter `v` throughout is twice the variance. -/
def snow (v x : ℝ) := (√π * √v)⁻¹ * rexp (-v⁻¹ * x^2)
def gust1 (v x : ℝ) := (2/v) * (x * snow v x)
def gust2 (v x : ℝ) := (2/v) * (x * gust1 v x - snow v x)
def vane (v x : ℝ) := erf (x / √v)
def lap (v x : ℝ) := x * vane v x + v * (snow v x - snow v 0)

@[fun_prop] theorem continuous_snow (v : ℝ) : Continuous (snow v) := by
  unfold snow
  fun_prop

@[fun_prop] theorem continuous_gust1 (v : ℝ) : Continuous (gust1 v) := by
  unfold gust1
  fun_prop

@[fun_prop] theorem continuous_gust2 (v : ℝ) : Continuous (gust2 v) := by
  unfold gust2
  fun_prop

@[fun_prop] theorem continuous_vane (v : ℝ) : Continuous (vane v) :=
  contDiff_erf.continuous.comp (by fun_prop)

@[fun_prop] theorem continuous_lap (v : ℝ) : Continuous (lap v) := by
  unfold lap
  fun_prop

section
variable {v w : ℝ}

theorem d_snow (x : ℝ) : HasDerivAt (snow v) (-gust1 v x) x := by
  unfold gust1 snow
  convert! ((((hasDerivAt_id' x).pow 2).const_mul (-v⁻¹)).exp.const_mul _) using 1
  simp only [Pi.pow_apply]
  ring

theorem d_gust1 (x : ℝ) : HasDerivAt (gust1 v) (-gust2 v x) x := by
  convert! ((hasDerivAt_id' x).mul (d_snow x)).const_mul (2/v) using 1
  unfold gust2
  ring

variable (hv : 0 < v)
include hv

theorem d_vane (x : ℝ) : HasDerivAt (vane v) (2 * snow v x) x := by
  convert! (hasDerivAt_erf _).comp x ((hasDerivAt_id' x).div_const √v) using 1
  unfold snow
  rw [div_pow, sq_sqrt hv.le]
  ring_nf

theorem d_lap (x : ℝ) : HasDerivAt (lap v) (vane v x) x := by
  convert! ((hasDerivAt_id' x).mul (d_vane hv x)).add
    (((d_snow x).sub_const (snow v 0)).const_mul v) using 1
  unfold gust1
  field_simp
  ring

theorem vane_top : Tendsto (vane v) atTop (𝓝 1) :=
  tendsto_erf_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < √v))

theorem vane_bot : Tendsto (vane v) atBot (𝓝 (-1)) := by
  unfold vane
  simpa [Function.comp_def, vane, neg_div] using
    ((vane_top hv).comp tendsto_neg_atBot_atTop).neg

theorem snow_moment (n : ℕ) : Integrable (fun x => x^n * snow v x) := by
  refine ((integrable_rpow_mul_exp_neg_mul_sq (inv_pos.mpr hv)
    (s := n) (by linarith [show (0 : ℝ) ≤ n by positivity])).const_mul
      (√π * √v)⁻¹).congr ?_
  exact .of_forall fun x => by simp only [snow, rpow_natCast]; ring

/-- Enough decay for absolute-value moments. -/
def Damp (f : ℝ → ℝ) := ∀ n : ℕ, Integrable (fun x => x^n * f x)

theorem damp_snow : Damp (snow v) := snow_moment hv

theorem damp_gust1 : Damp (gust1 v) := fun n =>
  ((damp_snow hv (n+1)).const_mul (2/v)).congr (.of_forall fun x => by
    simp only [gust1]; ring)

theorem damp_gust2 : Damp (gust2 v) := fun n =>
  (((damp_gust1 hv (n+1)).sub (damp_snow hv n)).const_mul
    (2/v)).congr (.of_forall fun x => by simp only [gust2, Pi.sub_apply]; ring)

omit hv in
theorem Damp.i {f} (h : Damp f) : Integrable f := by simpa using h 0

omit hv in
theorem Damp.x {f} (h : Damp f) : Integrable (fun x => x * f x) := by
  simpa using h 1

omit hv in
theorem Damp.shift {f} (h : Damp f) (t : ℝ) : Integrable (fun x => (t+x) * f x) := by
  simp_rw [add_mul]
  exact (h.i.const_mul _).add h.x

omit hv in
theorem Damp.absShift {f} (h : Damp f) (t : ℝ) : Integrable (fun x => |t+x| * f x) :=
  (h.shift t).mono ((by fun_prop : Continuous fun x => |t+x|).aestronglyMeasurable.mul
    h.i.aestronglyMeasurable) (.of_forall fun x => by simp)

private theorem bend {f g : ℝ → ℝ} (hf : Damp f) (hg : Integrable g)
    {h a : ℝ} (d : ∀ x, HasDerivAt g ((h+x) * f x - a * snow v x) x) :
    (∫ x, |h+x| * f x) = a * vane v h - 2 * g (-h) := by
  have id : Integrable (fun x => (h+x) * f x - a * snow v x) :=
    (hf.shift _).sub ((damp_snow hv).i.const_mul _)
  have b := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ => d x) id.integrableOn hg.integrableOn
  have t := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => d x) id.integrableOn hg.integrableOn
  let G (x : ℝ) := g x + a/2 * vane v x
  have dg (x : ℝ) : HasDerivAt G ((h+x) * f x) x := by
    convert! (d x).add ((d_vane hv x).const_mul (a/2)) using 1
    ring
  rw [← integral_add_compl (s := Set.Iic (-h)) measurableSet_Iic (hf.absShift h),
    Set.compl_Iic]
  rw [integral_Iic_of_hasDerivAt_of_tendsto' _ (hf.absShift h).integrableOn
    ((b.add ((vane_bot hv).const_mul (a/2))).neg)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' _ (hf.absShift h).integrableOn
    (t.add ((vane_top hv).const_mul (a/2)))]
  · simp only [vane, neg_div, erf_neg]
    ring
  · intro x hx
    rw [abs_of_nonneg (by linarith [hx.out])]
    exact dg x
  · intro x hx
    rw [abs_of_nonpos (by linarith [hx.out]), neg_mul]
    exact (dg x).neg

theorem snow_abs (h : ℝ) :
    (∫ x, |h+x| * snow v x) = h * vane v h + v * snow v h := by
  rw [bend hv (damp_snow hv) ((damp_snow hv).i.const_mul (-v/2)) (a := h)]
  · simp only [snow, neg_sq]; ring
  · intro x
    convert! (d_snow x).const_mul (-v/2) using 1
    unfold gust1
    field_simp
    ring

theorem gust_abs (h : ℝ) :
    (∫ x, |h+x| * gust1 v x) = vane v h := by
  rw [bend hv (damp_gust1 hv) ((damp_snow hv).shift h).neg (a := 1)]
  · simp
  · intro x
    convert! (((hasDerivAt_id' x).const_add h).mul (d_snow x)).neg using 1
    ring

theorem snow_integral : (∫ x, snow v x) = 1 := by
  have h := integral_of_hasDerivAt_of_tendsto (d_vane hv)
    ((damp_snow hv).i.const_mul _) (vane_bot hv) (vane_top hv)
  rw [integral_const_mul] at h
  linarith

omit hv in
theorem vane_i {f : ℝ → ℝ} (h : Integrable f) :
    Integrable (fun x => vane v x * f x) :=
  h.bdd_mul (continuous_vane v).aestronglyMeasurable
    (.of_forall fun _ => (abs_erf_lt_one _).le)

theorem snow_i {f : ℝ → ℝ} (h : Integrable f) :
    Integrable (fun x => snow v x * f x) := by
  refine h.bdd_mul (c := (√π * √v)⁻¹) (continuous_snow v).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [snow, norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)))

theorem lap_i {f : ℝ → ℝ} (h : Damp f) : Integrable (fun x => lap v x * f x) :=
  ((vane_i (v := v) h.x).add (((snow_i hv h.i).sub (h.i.const_mul (snow v 0))).const_mul v)).congr
    (.of_forall fun x => by simp only [lap, Pi.add_apply, Pi.sub_apply]; ring)

theorem snow_joint (hw : 0 < w) :
    (∫ x, snow v x * snow w x) = snow (v+w) 0 := by
  have e (x : ℝ) :
      snow v x * snow w x = snow (v+w) 0 * snow (v*w/(v+w)) x := by
    unfold snow
    rw [mul_mul_mul_comm, ← exp_add]
    rw [show -v⁻¹ * x^2 + -w⁻¹ * x^2 = -(v*w/(v+w))⁻¹ * x^2 by field_simp; ring]
    rw [sq (0 : ℝ), zero_mul, mul_zero, exp_zero, sqrt_div (by positivity), sqrt_mul hv.le]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, snow_integral (by positivity), mul_one]

theorem gust_joint (hw : 0 < w) :
    (∫ x, vane v x * gust1 w x) = 2 * snow (v+w) 0 := by
  have i : Integrable (fun x => 2 * snow v x * snow w x) := by
    simp_rw [mul_assoc]
    exact (snow_i hv (damp_snow hw).i).const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => d_vane hv x) (fun x _ => d_snow x)
    (vane_i (damp_gust1 hw).i.neg) i (vane_i (damp_snow hw).i)
  simp only [mul_neg, integral_neg, neg_inj, mul_assoc] at h
  rw [h, integral_const_mul, snow_joint hv hw]

theorem lap_joint (hw : 0 < w) :
    (∫ x, lap v x * gust2 w x) = 2 * snow (v+w) 0 := by
  have i : Integrable (fun x => lap v x * -gust2 w x) := by
    simp_rw [mul_neg]
    exact (lap_i hv (damp_gust2 hw)).neg
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => d_lap hv x) (fun x _ => d_gust1 x) i
    (vane_i (damp_gust1 hw).i) (lap_i hv (damp_gust1 hw))
  simp only [mul_neg, integral_neg, neg_inj] at h
  rw [h, gust_joint hv hw]

theorem flutter {G H : ℝ → ℝ} (z : ℂ) :
    (∫ x : Plane, (z * (G (x 1) * (snow v (x 0) * H (x 1)) : ℝ))) =
      z * (↑(∫ x, G x * H x) : ℂ) := by
  rw [integral_const_mul, integral_complex_ofReal]
  simp_rw [mul_left_comm (G _) (snow _ _)]
  rw [show (∫ x : Plane, snow v (x 0) * (G (x 1) * H (x 1))) =
      (∫ y : ℝ × ℝ, snow v y.1 * (G y.2 * H y.2) ∂(volume.prod volume)) from
        (volume_preserving_finTwoArrow ℝ).integral_comp' (fun y => snow v y.1 * (G y.2 * H y.2)),
    integral_prod_mul (snow v) (fun x => G x * H x), snow_integral hv, one_mul]
end

variable [Zoom]

/-- A screen density with Gaussian or differentiated-Gaussian limit. -/
structure Scarf (f : Y → KC) (v : ℝ) (H : ℝ → ℝ) (z : ℂ) : Prop extends Wisp f where
  pos : 0 < v
  cont : Continuous H
  dye {y x} (h : Shadows y x) :
    Shadows (f y) (z * ↑(snow v (x 0) * H (x 1)))

theorem one_feather (y : Y) : 1 ≤ feather y :=
  le_add_of_nonneg_right (by positivity)

theorem feather_pos (y : Y) : 0 < feather y := zero_lt_one.trans_le (one_feather y)

theorem ltd {x : K} (h : x ≲ₖ 1) : Limited x := by
  obtain ⟨_, e⟩ := kbound_one_iff.mp h
  exact .of_bound e

theorem feather_one (y : Y) : 1 ≲ₖ feather y := by
  apply KBound.of_abs_le
  simpa [abs_of_pos (feather_pos y)] using one_feather y

theorem feather_y (y : Y) : y 1 ≲ₖ feather y :=
  .of_abs_le (((le_max_right ..).trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_abs_self _))

variable {f g : Y → KC} {v w : ℝ} {H : ℝ → ℝ} {z : ℂ}

theorem Wisp.tint (h : Wisp f) {Q : Y → KC} (l : Lifts Q)
    (b : ∀ y, (Q y).abs ≲ₖ feather y) :
    Wisp (fun y => Q y * f y) where
  lifts := l.mul h.lifts
  support := by
    obtain ⟨t, a, b, c⟩ := h.support
    exact ⟨t, a, b, fun y hy p => c y hy (right_ne_zero_of_mul p)⟩
  rapid n y := by
    apply ltd
    rw [KC.abs_mul]
    refine KBound.trans ?_ (h.rapid (n+1) y).keelBound
    rw [pow_succ, mul_assoc]
    exact KBound.refl _ |>.mul ((b _).mul .rfl)

section
variable [RenderIntegrationTheory]

theorem Scarf.tint (h : Scarf f v H z)
    {Q : Y → KC} {u : ℂ} {G : ℝ → ℝ} (c : Continuous G)
    (l : Lifts Q) (b : ∀ y, (Q y).abs ≲ₖ feather y)
    (s : ∀ y x, Shadows y x → Shadows (Q y) (u * G (x 1))) :
    Shadows (∫ᶻ y, Q y * f y) ((u*z) * (↑(∫ x, G x * H x) : ℂ)) := by
  rw [← flutter h.pos]
  refine (h.toWisp.tint l b).limit ?_ ?_
  · have := h.cont
    fun_prop
  · intro y x k
    convert (s _ _ k).mul (h.dye k) using 1
    push_cast
    ring

/-- Absolute moment. -/
def arc (f : Y → KC) (t : K) : KC :=
  ∫ᶻ y, KC.ofK |t + y 1| * f y

def bendArc (f : Y → KC) (t : K) : KC := arc f t - arc f 0

theorem Scarf.arc (h : Scarf f v H z) {t : K} {r : ℝ} (s : Shadows t r) :
    Shadows (Puff.arc f t) (z * (↑(∫ x, |r+x| * H x) : ℂ)) := by
  rw [← one_mul z]
  apply h.tint (by fun_prop : Continuous fun x => |r+x|) (Q := fun y => KC.ofK |t+y 1|)
  · exact ((LiftsOn.const _).add (LiftsOn.id.apply 1)).abs.ofK
  · intro y
    rw [KC.abs_ofK, abs_abs]
    exact ((s.keelBound.trans (feather_one y)).add (feather_y y)).abs
  · intro y x k
    rw [one_mul]
    exact (s.add (k.apply 1)).abs.ofK

theorem Scarf.vane (h : Scarf f v (gust1 v) z)
    {t : K} {r : ℝ} (s : Shadows t r) :
    Shadows (Puff.arc f t) (z * vane v r) :=
  gust_abs h.pos r ▸ h.arc s

theorem Scarf.flake (h : Scarf f v (snow v) z)
    {t : K} {r : ℝ} (s : Shadows t r) :
    Shadows (bendArc f t) (z * lap v r) := by
  have k := (h.arc s).sub (h.arc Shadows.zero)
  rw [snow_abs h.pos, snow_abs h.pos] at k
  unfold bendArc
  convert k using 1
  unfold lap
  push_cast
  ring

theorem Wisp.arc_cost (h : Wisp f) {t : K} {y : Y} (s : t ≲ₖ feather y) :
    (Puff.arc f t).abs ≲ₖ feather y := by
  have k := h.tint
    (show Lifts (fun x : Y => KC.ofK (feather y)⁻¹ * KC.ofK |t+x 1|) from
      (LiftsOn.const _).mul (((LiftsOn.const _).add (LiftsOn.id.apply 1)).abs.ofK))
    (fun x => by
      rw [KC.abs_mul, KC.abs_ofK, KC.abs_ofK, abs_abs, abs_of_pos (inv_pos.mpr (feather_pos _))]
      have := feather_pos y
      kgrow [s, feather_one y, feather_one x, feather_y x])
  have b := k.bound
  simp_rw [mul_assoc, integralZ_const_mul_c] at b
  have l := (limited_norm_iff.mpr b).keelBound
  change (KC.ofK _ * Puff.arc _ _).abs ≲ₖ 1 at l
  rw [KC.abs_mul, KC.abs_ofK, abs_of_pos (inv_pos.mpr (feather_pos _))] at l
  kgrow [l, feather_one y]

variable [IntegrationTheory] [GenericTheory]

omit [RenderIntegrationTheory] in
theorem arc_lifts (h : IntegrableZ f volumeZ) : Lifts (arc f) := by
  refine LiftsOn.integralZ ?_ ?_
  · have i : LiftsOn (fun a : K × Y => a) (Set.univ ×ˢ volumeZ.set) := .id
    exact ((i.fst.add (i.snd.apply 1)).abs.ofK).mul
      (h.lifts.comp LiftsOn.id.snd fun _ k => k.2)
  · obtain ⟨t, a, b, c⟩ := h.support
    exact ⟨t, a, b, fun _ _ y hy k => c y hy (right_ne_zero_of_mul k)⟩

theorem Scarf.pair {u : ℂ}
    (h : Scarf f v (gust1 v) z) (j : Scarf g w (gust1 w) u) :
    Shadows (∫ᶻ y, Puff.arc g (y 1) * f y) ((u*z) * (2 * snow (w+v) 0)) := by
  have k := h.tint (continuous_vane w)
    ((arc_lifts j.toIntegrableZ).comp (LiftsOn.id.apply 1) (by intro; intros; trivial))
    (fun y => j.arc_cost (feather_y y))
    (fun y x s => j.vane (s.apply 1))
  rw [gust_joint j.pos h.pos] at k
  push_cast at k
  exact k

theorem Scarf.pole {u : ℂ}
    (h : Scarf f v (gust2 v) z) (j : Scarf g w (snow w) u) :
    Shadows (∫ᶻ y, bendArc g (y 1) * f y) ((u*z) * (2 * snow (w+v) 0)) := by
  have k := h.tint (continuous_lap w) (Q := fun y => bendArc g (y 1))
    (((arc_lifts j.toIntegrableZ).comp (LiftsOn.id.apply 1)
      (by intro; intros; trivial)).sub (LiftsOn.const _))
    (fun y => by
      unfold bendArc
      kgrow [j.arc_cost (feather_y y), j.arc_cost (y := y) KBound.zero])
    (fun y x s => j.flake (s.apply 1))
  rw [lap_joint j.pos h.pos] at k
  push_cast at k
  exact k

end

/-! ## Schwartz approximations -/

open Ward
variable [Apprentice] [QuadTheory] [SobTheory]
set_option linter.unusedSectionVars false

variable {p q : Y → KC} {b : Ultra.Budget}

/-- Approximate a screen state (or density) `f` by `p`.
Off the base budget we approximate by zero. This is useful for
the weak ruling, with its floating aspect ratio. -/
structure Mist (b : Ultra.Budget) (f p : Y → KC) : Prop where
  soft : SoftZ f
  ideal : SoftZ p
  bound (j : ℕ) : sob j f ≲ₖ[b] 1
  gap (j : ℕ) : sob j (f - p) ≺ₖ[b] 1
  faint : b ≠ .base → p = 0

namespace Mist

theorem add (h : Mist b f p) (k : Mist b g q) : Mist b (f+g) (p+q) where
  soft := h.soft.add k.soft
  ideal := h.ideal.add k.ideal
  bound j :=
    KBound.trans (.of_le (sob_nonneg ..) (sob_add_le h.soft k.soft _))
      ((h.bound j).add (k.bound j))
  gap j := by
    rw [add_sub_add_comm]
    exact KBound.trans_strict (.of_le (sob_nonneg ..)
      (sob_add_le (h.soft.sub h.ideal) (k.soft.sub k.ideal) _))
      ((h.gap j).add (k.gap j))
  faint e := by rw [h.faint e, k.faint e, zero_add]

theorem faintly (sf : SoftZ f) (s : ∀ j, sob j f ≺ₖ[b] 1) :
    Mist b f 0 :=
  ⟨sf, .zero, fun j => (s j).bound, fun j => by simpa using s j, fun _ => rfl⟩

theorem stable (h : Mist b f p) (e : Mist b (g-f) 0) :
    Mist b g p := by simpa using e.add h

private theorem op (h : Mist b f p)
    {A : (Y → KC) → (Y → KC)}
    (s : ∀ r, SoftZ r → SoftZ (A r))
    (d : ∀ r t, SoftZ r → SoftZ t → A (r-t) = A r - A t)
    (a : ∀ j, ∃ i, ∀ r, SoftZ r → sob j (A r) ≲ₖ[b] sob i r) :
    Mist b (A f) (A p) where
  soft := s _ h.soft
  ideal := s _ h.ideal
  bound j := by
    obtain ⟨i, k⟩ := a j
    exact (k _ h.soft).trans (h.bound i)
  gap j := by
    obtain ⟨i, k⟩ := a j
    rw [← d _ _ h.soft h.ideal]
    exact (k _ (h.soft.sub h.ideal)).trans_strict (h.gap i)
  faint e := by rw [h.faint e, ← sub_self f, d f f h.soft h.soft, sub_self, sub_self]

theorem smul (h : Mist b f p) {c : KC} (hc : c.abs ≲ₖ[b] 1) :
    Mist b (c • f) (c • p) := by
  refine h.op (fun _ k => k.const_smul c) (fun _ _ _ _ => smul_sub ..)
    (fun j => ⟨j, fun _ _ => ?_⟩)
  rw [sob_smul]
  kgrow [hc]

theorem smulK (h : Mist b f p) {c : K} (hc : c ≲ₖ[b] 1) :
    Mist b (c • f) (c • p) := by
  refine h.op (fun _ k => k.const_smul c) (fun _ _ _ _ => smul_sub ..)
    (fun j => ⟨j, fun _ _ => ?_⟩)
  rw [sob_smulK]
  kgrow [hc]

theorem star (h : Mist b f p) :
    Mist b (fun y => conj (f y)) (fun y => conj (p y)) :=
  h.op (A := fun r y => conj (r y)) (fun _ k => k.conj)
    (fun _ _ _ _ => funext fun _ => map_sub _ _ _)
    (fun j => ⟨j, fun _ k => (sob_conj k j).symm ▸ KBound.refl _⟩)

theorem ideal_bound (h : Mist b f p) (j) : sob j p ≲ₖ[b] 1 := by
  have d := sob_add_le h.soft (show SoftZ ((-1 : K) • (f-p)) from
    (h.soft.sub h.ideal).const_smul (-1 : K)) j
  rw [sob_smulK, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel, abs_neg,
    abs_one, one_mul] at d
  exact KBound.trans (.of_le (sob_nonneg ..) d)
    ((h.bound j).add (h.gap j).bound)

theorem mul (h : Mist b f p) (k : Mist b g q) : Mist b (f*g) (p*q) where
  soft := h.soft.mul k.soft
  ideal := h.ideal.mul k.ideal
  bound j := KBound.trans (sob_mul h.soft k.soft j).up
    (by kgrow [h.bound j, k.bound (max j 4)])
  gap j := by
    have x := h.soft.sub h.ideal
    have y := k.soft.sub k.ideal
    rw [show f*g - p*q = (f-p)*g + p*(g-q) by ring]
    refine KBound.trans_strict (.of_le (sob_nonneg ..)
      (sob_add_le (u := (f-p)*g) (v := p*(g-q)) (x.mul k.soft) (h.ideal.mul y) j)) ?_
    exact KStrict.add
      ((sob_mul x k.soft j).up.trans_strict (by kgrow [h.gap j, k.bound (max j 4)]))
      ((sob_mul h.ideal y j).up.trans_strict (by kgrow [h.ideal_bound j, k.gap (max j 4)]))
  faint e := by rw [h.faint e, zero_mul]

theorem rot (h : Mist b f p) (θ : K) : Mist b (qRot θ f) (qRot θ p) :=
  h.op (fun _ k => soft_qRot k _) (fun _ _ _ _ => qRot_sub_state ..)
    (fun j => ⟨j, fun _ k => by rw [sob_qRot k]⟩)

theorem dil (h : Mist b f p) {s : K} (hs : s ≐ₖ[b] 1) :
    Mist b (qDil s f) (qDil s p) :=
  h.op (fun _ k => soft_qDil k _) (fun _ _ _ _ => qDil_sub_state ..)
    (fun j => ⟨j, fun r k => (sob_qDil k s j).up.trans (by
      have w : (|s| + |s|⁻¹)^j ≲ₖ[b] 1 := by
        rw [← one_pow j]
        exact KBound.pow (by kgrow [hs]) _
      simpa using w.mul (KBound.refl (sob j r)))⟩)

theorem coord (h : Mist b f p) :
    Mist b (fun y => y 1 • f y) (fun y => y 1 • p y) := by
  refine h.op (A := fun r y => y 1 • r y) ?_
    (fun _ _ _ _ => funext fun _ => smul_sub ..)
    (fun j => ⟨_, fun _ k => (sob_coord k j 1).up⟩)
  rintro _ ⟨_, k⟩
  exact ⟨_, k.smul_of_right (LiftsOn.id.apply 1) (fun _ => Hol.id.apply 1)⟩

end Mist

abbrev vertical : Y := arr2 0 1

def drift (a c : KC) (f : Y → KC) (y : Y) : KC :=
  -a * difZ f y vertical + KC.I * c * ↑(y 1) * f y

namespace Mist

theorem deriv (h : Mist b f p) :
    Mist b (fun y => difZ f y vertical) (fun y => difZ p y vertical) :=
  h.op (A := fun r y => difZ r y vertical) (fun _ k => k.difZ _)
    (fun _ _ s t => funext fun y => (s.holAt y).difZ_sub (t.holAt y) _)
    (fun j => ⟨j+1, fun _ k => by
      have l : knorm vertical = 1 := by
        simpa [vertical, yDir] using knorm_yDir (K.pi/2)
      simpa [l] using (sob_dif k j vertical).up⟩)

theorem drift (h : Mist b f p) {a c : KC}
    (ha : a.abs ≲ₖ[b] 1) (hc : c.abs ≲ₖ[b] 1) :
    Mist b (drift a c f) (drift a c p) := by
  have e (r) : Puff.drift a c r =
      (-a) • (fun y => difZ r y vertical) + (KC.I*c) • (fun y : Y => y 1 • r y) := by
    funext y
    simp only [Puff.drift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, KC.smul_def, mul_assoc]
  rw [e, e]
  exact (h.deriv.smul (by kgrow [ha])).add (h.coord.smul (by kgrow [hc]))

/-- It suffices to control quadrature magnitude to pass the approximation. -/
theorem density (h : Mist b f p) (k : Mist b g q) {a c : K}
    (w : (KC.mk a c).abs ≐ₖ[b] 1) :
    Mist b (qDens a c f g) (qDens a c p q) := by
  let z := KC.mk a c
  have ne : z.abs ≠ 0 := by
    change z.abs ≐ₖ[b] 1 at w
    kgrow [w]
  obtain ⟨θ, -, e⟩ := z.exists_phase_Ico
  have x : z.abs * K.cos θ = a := by simpa [z] using congrArg KC.re e
  have y : z.abs * K.sin θ = c := by simpa [z] using congrArg KC.im e
  have t := ((k.rot θ).dil w).star.mul ((h.rot θ).dil w)
  rw [← x, ← y,
    funext (qDens_eq h.soft k.soft ne θ), funext (qDens_eq h.ideal k.ideal ne θ)]
  exact t

theorem base (h : Mist b f p) (j) : sob j f ≲ₖ 1 := by
  by_cases e : b = .base
  · rw [← e]; exact h.bound j
  · simpa [h.faint e] using (h.gap j).down.bound

theorem shadow (h : Mist b f p) {y : Y} {z : ℂ} (s : Shadows (p y) z) :
    Shadows (f y) z := by
  have w := abs_sob (u := f-p) (h.soft.sub h.ideal) y
  have k := (w.up.trans_strict (h.gap 2)).keelVanishC
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using k.add s

theorem wisp (h : Mist b f p) : Wisp f where
  toIntegrableZ := h.soft.integrableZ
  rapid n y := by
    have p0 := (feather_pos y).le
    have le : feather y ≲ₖ 1 + knorm y := by
      apply KBound.of_le p0
      apply add_le_add le_rfl
      rw [knorm, pairZ_pi, Fin.sum_univ_two, pairZ_k, pairZ_k, ← sq, ← sq]
      apply max_le <;> rw [← K.sqrt_sq_eq_abs] <;> apply K.sqrt_mono <;>
        linarith only [sq_nonneg (y 0), sq_nonneg (y 1)]
    have i := iter_sob h.soft n 0 y 0
    rw [iterZ_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at i
    exact ltd (((le.pow n).mul .rfl).trans (i.trans (h.base _)))

end Mist

/-! ## Gaussian kite -/

variable [RotateTheory]

def pad (A s : K) : Y → KC := A • qDil s kVac

def hand (s : K) (a c : KC) : KC := a / (s : KC)^2 + KC.I*c

def variance (s a b : K) := (a*s)^2 + (b/s)^2

/-- Unit-mass Gaussian density. -/
def coat (v : K) (y : Y) :=
  (K.pi * v)⁻¹ * K.exp (-pairZ y y / v)

def coat1 (v : K) (y : Y) :=
  (2/v) * (y 1 * coat v y)

def coat2 (v : K) (y : Y) :=
  (2/v) * (y 1 * coat1 v y - coat v y)

theorem pad_soft (A s : K) : SoftZ (pad A s) :=
  (soft_qDil softZ_kVac _).const_smul A

theorem vertical_pair (y : Y) : pairZ y vertical = y 1 := by
  simp [pairZ_pi, Fin.sum_univ_two, pairZ_k, vertical]

theorem pad_deriv (A s : K) (y : Y) :
    HasDifZ (pad A s) y vertical ((-(y 1) / s^2) • pad A s y) := by
  have d := ((HasDifZ.id (x := y) (v := vertical)).const_smul s⁻¹).comp
    (softZ_kVac.holAt _)
  rw [difZ_kVac, pairZ_smul_left, pairZ_smul_right, vertical_pair] at d
  rw [pad, Pi.smul_apply, smul_comm _ A, qDil, smul_comm _ s⁻¹,
    show -(y 1) / s^2 = -(s⁻¹ * (s⁻¹ * y 1)) by ring]
  exact (d.const_smul s⁻¹).const_smul A

theorem pad_drift (A s : K) (a c : KC) (y : Y) :
    drift a c (pad A s) y = hand s a c * (y 1 : KC) * pad A s y := by
  rw [drift, (pad_deriv A s y).difZ, KC.smul_def, hand]
  simp only [KC.ofK_div, KC.ofK_pow, KC.ofK_neg]
  ring

theorem double (A s : K) (a b c d : KC) (y : Y) :
    drift a b (drift c d (pad A s)) y =
      hand s c d * ((y 1 : KC)^2 * hand s a b - a) * pad A s y := by
  have k := ((HasDifZ.const (hand s c d)).mul
    (((HasDifZ.id (x := y) (v := vertical)).apply 1).smul (pad_deriv A s y)))
  have e : drift c d (pad A s) = fun z => hand s c d * (z 1 • pad A s z) := by
    funext z; rw [pad_drift, KC.smul_def, mul_assoc]
  rw [drift, e, k.difZ]
  rw [show vertical 1 = 1 from rfl]
  simp only [hand, KC.smul_def, KC.ofK_div, KC.ofK_pow, KC.ofK_neg, KC.ofK_one]
  ring

theorem pad_density (A : K) {s a t : K} (hs : s ≠ 0) (h : (a, t) ≠ 0) (y : Y) :
    qDens a t (pad A s) (pad A s) y =
      ↑(A^2 * coat (variance s a t) y) := by
  rw [pad, qDens_smulK_left, qDens_smulK_right, Pi.smul_apply, Pi.smul_apply,
    qDens_qDil_kVac h hs, coat, variance, KC.smul_def, KC.smul_def]
  rw [KC.ofK_mul (A^2), KC.ofK_pow]
  ring

theorem pad_mass (A : K) {s : K} (hs : s ≠ 0) (y : Y) :
    conj (pad A s y) * pad A s y = ↑(A^2 * coat (s^2) y) := by
  have h := qDens_eq (pad_soft A s) (pad_soft A s) (one_ne_zero) 0 y
  rw [K.cos_zero, K.sin_zero, one_mul, one_mul, pad_density A hs (by simp),
    qRot_zero (pad_soft ..)] at h
  simpa [qDil, variance] using h.symm

/-- Mixed ordinary/angular density, differentiating a varied dyad. -/
theorem pad_push (A : K) {s : K} (hs : s ≠ 0) (a b c d : KC) (y : Y) :
    let F := pad A s
    let d1 := drift a b
    let d2 := drift c d
    let w1 := drift (conj a) (conj b)
    let w2 := drift (conj c) (conj d)
    conj (F y) * d1 (d2 F) y + conj (w1 F y) * d2 F y +
    conj (w2 F y) * d1 F y + conj (w1 (w2 F) y) * F y =
      a*c * ↑(A^2 * coat2 (s^2) y) := by
  dsimp only
  rw [double, double, pad_drift, pad_drift, pad_drift, pad_drift]
  simp only [hand, map_add, map_mul, map_sub, map_pow, map_div₀, KC.conj_I,
    KC.conj_ofK, starRingEnd_self_apply, coat2, coat1, KC.ofK_mul, KC.ofK_sub,
    KC.ofK_div, KC.ofK_pow, KC.ofK_ofNat]
  have h := pad_mass A hs y
  rw [KC.ofK_mul, KC.ofK_pow] at h
  linear_combination
    a*c * (2/(s : KC)^2) * ((y 1 : KC)^2 * (2/(s : KC)^2) - 1) * h

private def reed (y : Y) : KC := (y 1 : KC) * kVac y

private theorem reed_soft : SoftZ reed := by
  have e : reed = fun y => y 1 • kVac y := by funext; rw [reed, KC.smul_def]
  rw [e]
  obtain ⟨_, h⟩ : SoftZ (kVac : Y → KC) := softZ_kVac
  exact ⟨_, h.smul_of_right (LiftsOn.id.apply 1) (fun _ => Hol.id.apply 1)⟩

private theorem reed_wave (θ : K) :
    qRot θ reed = (KC.phase θ)⁻¹ • reed := by
  have n : (K.sqrt 2 : KC) ≠ 0 :=
    fun h => (K.sqrt_pos.mpr zero_lt_two).ne' ((KC.ofK_eq_zero _).mp h)
  have e : reed = ((K.sqrt 2 : KC)/2) • kCreate 1 1 kVac := by
    funext y
    rw [reed, Pi.smul_apply, kCreate_one, difZ_kVac, pairZ_pi, Fin.sum_univ_two,
      pairZ_k, pairZ_k]
    simp [KC.smul_def]
    field_simp
    ring
  apply (eq_inv_smul_iff₀ (KC.phase_ne_zero θ)).mpr
  rw [e, qRot_smul, smul_comm, ← kCreate_qRot softZ_kVac, qRot_kVac]

private theorem reed_ratio {a t : K} (h : (a, t) ≠ 0) (y : Y) :
    qDens a t reed kVac y =
      ((↑a-KC.I*↑t) / ↑(a^2+t^2) * ↑(y 1)) * qDens a t kVac kVac y := by
  let z := KC.mk a t
  have zn : z ≠ 0 := fun e =>
    h (Prod.ext (by simpa [z] using congrArg KC.re e) (by simpa [z] using congrArg KC.im e))
  have s := KC.abs_pos.mpr zn
  obtain ⟨θ, -, e⟩ := z.exists_phase_Ico
  have x : z.abs * K.cos θ = a := by simpa [z] using congrArg KC.re e
  have w : z.abs * K.sin θ = t := by simpa [z] using congrArg KC.im e
  have r : a^2+t^2 = z.abs^2 := by rw [KC.sq_abs, KC.normSq_apply]; simp [z]
  have d : (a : KC) - KC.I*↑t = ↑z.abs * (KC.phase θ)⁻¹ := by
    rw [← KC.phase_neg]
    apply KC.ext
    · simpa using x.symm
    · simpa using congrArg Neg.neg w.symm
  rw [d, r, ← x, ← w, qDens_eq reed_soft softZ_kVac s.ne',
    qDens_eq softZ_kVac softZ_kVac s.ne', reed_wave, qRot_kVac]
  have n : (z.abs : KC) ≠ 0 := fun e => s.ne' ((KC.ofK_eq_zero _).mp e)
  simp only [qDil, Pi.smul_apply, smul_eq_mul, reed,
    KC.smul_def, KC.ofK_mul, KC.ofK_pow, KC.ofK_inv]
  rw [show (↑z.abs * (KC.phase θ)⁻¹) / (↑z.abs : KC)^2 =
    (↑z.abs : KC)⁻¹ * (KC.phase θ)⁻¹ by field_simp]
  ring

theorem pad_density_drift (A : K) {s a t : K} (hs : s ≠ 0) (h : (a, t) ≠ 0)
    (c d : KC) (y : Y) :
    qDens a t (drift c d (pad A s)) (pad A s) y =
      (hand s c d * (↑a * ↑s^2 - KC.I * ↑t) / 2) *
        ↑(A^2 * coat1 (variance s a t) y) := by
  have n : (s : KC) ≠ 0 := fun e => hs ((KC.ofK_eq_zero _).mp e)
  have e : drift c d (pad A s) =
      (hand s c d * s * A) • qDil s reed := by
    funext x; rw [pad_drift]
    simp only [pad, qDil, reed, Pi.smul_apply, KC.smul_def, smul_eq_mul, KC.ofK_mul,
      KC.ofK_inv]
    field_simp
  have w : (a*s, t/s) ≠ 0 := by simpa [Prod.ext_iff, hs] using h
  rw [e, pad, qDens_smul_left, qDens_smulK_right, qDens_qDil reed_soft softZ_kVac h hs,
    Pi.smul_apply, Pi.smul_apply, reed_ratio w, qDens_kVac w, variance, coat1, coat,
    smul_eq_mul, KC.smul_def]
  generalize (a*s)^2+(t/s)^2 = V
  simp only [KC.ofK_mul, KC.ofK_div, KC.ofK_pow, KC.ofK_ofNat]
  have i : ↑s * (↑a * ↑s - KC.I * (↑t / ↑s)) =
      ↑a * ↑s^2 - KC.I * ↑t := by field_simp
  rw [← i]
  ring

/-! ## Densities through projection -/

theorem coat_sh {v : K} {u : ℝ} (p : 0 < u) (h : Shadows v u)
    {y : Y} {x : Plane} (s : Shadows y x) :
    Shadows (coat v y) (snow u (x 0) * snow u (x 1)) := by
  rw [coat, pairZ_pi, Fin.sum_univ_two, pairZ_k, pairZ_k]
  have d := ((s.apply 0).mul (s.apply 0)).add ((s.apply 1).mul (s.apply 1))
  convert! ((Shadows.pi_const.mul h).inv (by positivity)).mul (d.neg.div h p.ne').exp using 1
  rw [snow, snow, mul_mul_mul_comm, ← Real.exp_add, ← sq,
    inv_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt p.le]
  ring_nf

theorem coat1_sh {v : K} {u : ℝ} (p : 0 < u) (h : Shadows v u)
    {y : Y} {x : Plane} (s : Shadows y x) :
    Shadows (coat1 v y) (snow u (x 0) * gust1 u (x 1)) := by
  unfold coat1 gust1
  convert! ((Shadows.ofNat 2).div h p.ne').mul ((s.apply 1).mul (coat_sh p h s)) using 1
  ring

theorem coat2_sh {v : K} {u : ℝ} (p : 0 < u) (h : Shadows v u)
    {y : Y} {x : Plane} (s : Shadows y x) :
    Shadows (coat2 v y) (snow u (x 0) * gust2 u (x 1)) := by
  unfold coat2 gust2
  convert! ((Shadows.ofNat 2).div h p.ne').mul
    (((s.apply 1).mul (coat1_sh p h s)).sub (coat_sh p h s)) using 1
  ring

/-- Ket coefficient. `w` is the intrinsic squared dilation. -/
def palm (w a t : ℝ) (c d : ℂ) : ℂ :=
  (c / w + Complex.I*d) * (↑a * ↑w - Complex.I * t) / 2

theorem palm_joint {w : ℝ} (nw : w ≠ 0) (a t : ℝ) (c d : ℂ) :
    palm w a t c d + conj (palm w a t (conj c) (conj d)) = a*c + t*d := by
  unfold palm
  simp only [map_add, map_mul, map_div₀, map_sub, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, starRingEnd_self_apply]
  have : (w : ℂ) ≠ 0 := by exact_mod_cast nw
  field_simp
  linear_combination -2 * d * w * t * Complex.I_sq

def scatter (w a t : ℝ) := a^2 * w + t^2 / w

/-- Profile label data for a quadrature, with (twice-)variance parameter `v`.
The data on the right are formal in a faint ruling. -/
structure Focus (b : Ultra.Budget) (A s a t : K) (R w α τ v : ℝ) : Prop where
  size : (KC.mk a t).abs ≐ₖ[b] 1
  ne : s ≠ 0
  wide : 0 < w
  pos : 0 < v
  view : A = 0 ∧ R = 0 ∨
    Shadows (A^2) R ∧ Shadows (s^2) w ∧ Shadows a α ∧ Shadows t τ ∧
    scatter w α τ = v

namespace Focus
variable {A s a t : K} {R w α τ : ℝ}

theorem pair_ne (h : Focus b A s a t R w α τ v) : (a, t) ≠ 0 := by
  rintro e
  have := h.size
  rw [Prod.ext_iff] at e
  simp at e; obtain ⟨rfl, rfl⟩ := e
  rw [show KC.mk 0 0 = 0 from KC.ext (by simp) (by simp)] at this
  rw [KC.abs_zero] at this
  kgrow [this]

private theorem shot (hw : 0 < w) (dw : Shadows (s^2) w)
    (da : Shadows a α) (dt : Shadows t τ) (e : scatter w α τ = v) :
    Shadows (variance s a t) v := by
  rw [variance, mul_pow, div_pow, ← e]
  exact ((da.pow 2).mul dw).add ((dt.pow 2).div dw hw.ne')

theorem snow (h : Focus b A s a t R w α τ v)
    (l : Mist b f (pad A s)) (k : Mist b g (pad A s)) :
    Scarf (qDens a t f g) v (snow v) R where
  toWisp := (l.density k h.size).wisp
  pos := h.pos
  cont := continuous_snow v
  dye y := by
    apply (l.density k h.size).shadow
    rw [pad_density _ h.ne h.pair_ne]
    rcases h.view with ⟨rfl, rfl⟩ | ⟨m, dw, da, dt, e⟩
    · simp; exact .zero
    · rw [← Complex.ofReal_mul]
      exact (m.mul (coat_sh h.pos (shot h.wide dw da dt e) y)).ofK

theorem gust (h : Focus b A s a t R w α τ v)
    {c d : KC} {C D : ℂ} (mc : Shadows c C) (md : Shadows d D)
    (l : Mist b f (drift c d (pad A s))) (k : Mist b g (pad A s)) :
    Scarf (qDens a t f g) v (gust1 v) (palm w α τ C D * R) where
  toWisp := (l.density k h.size).wisp
  pos := h.pos
  cont := continuous_gust1 v
  dye y := by
    apply (l.density k h.size).shadow
    rw [pad_density_drift _ h.ne h.pair_ne]
    rcases h.view with ⟨rfl, rfl⟩ | ⟨m, dw, da, dt, e⟩
    · simp; exact .zero
    · rw [hand, ← KC.ofK_pow, mul_assoc (palm ..), ← Complex.ofReal_mul]
      exact ((((mc.div dw.ofK (Complex.ofReal_ne_zero.mpr h.wide.ne')).add
        (Shadows.I.mul md)).mul
        ((da.ofK.mul dw.ofK).sub (Shadows.I.mul dt.ofK))).div (Shadows.ofNat 2)
        (by norm_num)).mul (m.mul (coat1_sh h.pos (shot h.wide dw da dt e) y)).ofK

theorem gust_echo (h : Focus b A s a t R w α τ v)
    {c d : KC} {C D : ℂ} (mc : Shadows c C) (md : Shadows d D)
    (l : Mist b f (pad A s)) (k : Mist b g (drift c d (pad A s))) :
    Scarf (qDens a t f g) v (gust1 v) (conj (palm w α τ C D) * R) where
  toWisp := (l.density k h.size).wisp
  pos := h.pos
  cont := continuous_gust1 v
  dye y := by
    have d := ((h.gust mc md k l).dye y).conj
    rwa [conj_qDens k.soft l.soft h.pair_ne, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal] at d

end Focus

theorem Mist.push {s : K} {c : KC} {z : ℂ}
    (h : Mist b f (fun y => c * ↑(coat2 (s^2) y))) (p : 0 < v)
    (k : c = 0 ∧ z = 0 ∨ Shadows c z ∧ Shadows (s^2) v) :
    Scarf f v (gust2 v) z where
  toWisp := h.wisp
  pos := p
  cont := continuous_gust2 v
  dye y := h.shadow (by
    rcases k with ⟨rfl, rfl⟩ | ⟨l, d⟩
    · simpa using (Shadows.zero (A := KC) (R := ℂ))
    · exact l.mul (coat2_sh p d y).ofK)

theorem Mist.small {r : ℝ} (hr : 0 < r) (hb : b ≤ thin)
    (d : Band 0 f) (p : Price r f) : Mist b f 0 := by
  refine .faintly d.softZ fun j => ?_
  have i : Price r (sob j f) := by
    simpa using price_sob d le_rfl (KIPTheory.price_knorm2 d p) j
  refine KStrict.mono ?_ hb
  kgrow [i, hr]

theorem Mist.shift (h : Mist b f p) {r : ℝ} (hr : 0 < r) (hb : b ≤ thin)
    (d : Band 0 (g-f)) (i : Price r (g-f)) :
    Mist b g p := h.stable (.small hr hb d i)

theorem Mist.flex (h : Mist b f p) {s : K} (e : s-1 ≺ₖ[b] 1) :
    Mist b (qDil s f) p := by
  apply h.stable
  refine .faintly ((soft_qDil h.soft s).sub h.soft) fun j => ?_
  have l : |s-1| ≤ 1/2 := by
    have : |s-1| ≺ₖ 1/2 := by kgrow [e.down]
    simpa using this.lt.le
  refine (sob_qDil_sub h.soft l j).up.trans_strict ?_
  kgrow [e, h.bound (j+2)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.Puff
