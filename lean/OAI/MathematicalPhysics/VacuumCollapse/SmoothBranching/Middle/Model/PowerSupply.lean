module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.PowerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelCircleAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Deriving the linear radiation profile

* Kirchhoff formula local to the spacelike wedge
* Smoothness of conformal blow-up
* Propagating proxy estimates
* Transporting the linearized equations into the comparison chart
* Applying these to the transverse traceless Cartesian wave

Cf. CLK W5a–c. This file includes the regularity of `γ` and
vanishing of its double incoming slot from W5c, and supports
the later steps with a high-regularity proxy and a transport
lemma for the linearized vacuum and initial conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

namespace Kirchhoff

open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shell (a : V 3 → E × E) (p : V 4 × V 3) :=
  let x := sp p.1 + p.1 0 • p.2
  (a x).1 + p.1 0 • ((a x).2 + fderiv ℝ (fun y => (a y).1) x p.2)

/-- Data-to-spherical-means operator in flat 1+3.
Data pair (position, velocity). See `representation`.
-/
def echo (a : V 3 → E × E) (z : V 4) : E :=
  (4 * Real.pi)⁻¹ • ∫ w, shell a (z,w) ∂roundArea 3

def baseData (f : V 4 → E) : V 3 → E × E :=
  fun y => (f (tx 0 y), pd 0 f (tx 0 y))

/-! ## Kirchhoff representation on bounded cones

The flux calculation is similar in spirit to that for the inhomogeneous
equation in `Sphere.Linear.Mink`; here we use rotation fields on the sphere
and work in the spacelike wedge.
-/

abbrev e {n} (i : Fin n) : V n := Pi.single i 1

/-- Angular generator for the (i,j) plane. -/
def turn (i j : Fin 3) : V 3 →ₗ[ℝ] V 3 where
  toFun w := w i • e j - w j • e i
  map_add' := by intros; simp only [Pi.add_apply]; module
  map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module

lemma turn_skew (i j) (w : V 3) : w ⬝ᵥ turn i j w = 0 := by
  change w ⬝ᵥ (w i • e j - w j • e i) = 0
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
  simp [mul_comm]

lemma decomp (w : V 3) : ∑ j, w j • e j = w := by
  ext; simp [Finset.sum_apply, e, Pi.single_apply]

lemma sum_turn (i) (w : V 3) (hw : rad w = 1) :
    ∑ j, w j • turn i j w = w i • w - e i := by
  change ∑ j, w j • (w i • e j - w j • e i) = _
  simp_rw [smul_sub, smul_comm _ (w i)]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, decomp]
  conv_lhs => rhs; arg 2; ext j; rw [smul_smul]
  rw [← Finset.sum_smul, ← dotProduct, ← rad_sq, hw, one_pow, one_smul]

lemma turn_trace (i) (w : V 3) : ∑ j, turn i j w j = 2 * w i := by
  change ∑ j, (w i • e j - w j • e i) j = _
  simp [e, Pi.single_apply, Finset.sum_sub_distrib]
  ring

/-- Sphere integration by parts against one rotational derivative.
Use `F i w` equal to the spatial derivative in direction i. -/
lemma integral_turn {F : Fin 3 → V 3 → E}
    (h : ∀ i w, rad w = 1 → ContDiffAt ℝ 1 (F i) w) :
    ∫ w, ∑ i, (fderiv ℝ (F i) w (w i • w - e i) + (2 * w i) • F i w)
      ∂roundArea 3 = 0 := by
  let f i j (w : V 3) := w j • F i w
  have hf i j w (hw : rad w = 1) : ContDiffAt ℝ 1 (f i j) w := ContDiffAt.smul (by fun_prop) (h i w hw)
  let g i j w := fderiv ℝ (f i j) w (turn i j w)
  have hg i j : Integrable (g i j) (roundArea 3) :=
    Round.integrable fun w hw => (((hf i j w hw).continuousAt_fderiv one_ne_zero).clm_apply
      (turn i j).continuous_of_finiteDimensional.continuousAt).continuousWithinAt
  trans ∫ w, ∑ i, ∑ j, g i j w ∂roundArea 3
  · apply integral_congr_ae
    filter_upwards [Round.ae_unit] with w hw
    apply Finset.sum_congr rfl
    intro i _
    rw [← sum_turn i w hw, map_sum, ← turn_trace i w, Finset.sum_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    unfold g f
    rw [fderiv_fun_smul (by fun_prop) ((h i w hw).differentiableAt one_ne_zero),
      show fderiv ℝ (fun w => w j) w = _ from
        (ContinuousLinearMap.proj j : V 3 →L[ℝ] ℝ).fderiv]
    rfl
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hg i j)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun j _ => hg i j)]
  exact Finset.sum_eq_zero fun j _ => Round.integral_skew _ (turn_skew i j) (hf i j)

/-- Spatial inclusion. -/
def spatial : V 3 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ _)

lemma spatial_e (i) : spatial (e i) = e i.succ := tx_single_succ ..

/-- Cone base z, distance r, direction w. -/
def point (z : V 4) (r : ℝ) (w : V 3) : V 4 :=
  z + r • (spatial w - e 0)

variable {z : V 4} {r : ℝ} {w : V 3} {f : V 4 → E}

/-- Quantity whose average doesn't change down the cone. -/
def flux (f : V 4 → E) (z : V 4) (r : ℝ) (w : V 3) : E :=
  f (point z r w) + r • fderiv ℝ f (point z r w) (spatial w + e 0)

abbrev hess (f : V 4 → E) := fderiv ℝ (fderiv ℝ f)

lemma dir_deriv {p} (hf : ContDiffAt ℝ 2 f p) (v) :
    HasFDerivAt (fun x => fderiv ℝ f x v) ((hess f p).flip v) p :=
  (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp p
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

lemma flux_deriv (hf : ContDiffAt ℝ 2 f (point z r w)) :
    deriv (fun t => flux f z t w) r =
      r • (hess f (point z r w) (spatial w) (spatial w) - hess f (point z r w) (e 0) (e 0)) +
        (2 : ℝ) • fderiv ℝ f (point z r w) (spatial w) := by
  have d : HasDerivAt (fun t => point z t w) (spatial w - e 0) r :=
    by simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const (spatial w - e 0)).const_add z
  have h₁ := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq r d rfl
  have h₂ := (dir_deriv hf (spatial w + e 0)).comp_hasDerivAt_of_eq r d rfl
  refine (h₁.add ((hasDerivAt_id' r).smul h₂)).deriv.trans ?_
  rw [ContinuousLinearMap.flip_apply]
  simp only [Function.comp_apply, map_add, map_sub, one_smul, hess, sub_apply]
  rw [(hf.isSymmSndFDerivAt (by simp)).eq (spatial w) (e 0)]
  module

/-- Pointwise flat wave equation. -/
structure Wave (f : V 4 → E) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 2 f p
  wave : pd 0 (pd 0 f) p = ∑ i : Fin 3, pd i.succ (pd i.succ f) p

lemma Wave.hess_time {p} (h : Wave f p) :
    hess f p (e 0) (e 0) =
      ∑ i, hess f p (spatial (e i)) (spatial (e i)) := by
  have hh i : pd i (pd i f) p = hess f p (e i) (e i) := by
    unfold pd
    rw [(dir_deriv h.cd _).fderiv]; rfl
  simpa only [hh, spatial_e] using h.wave

def spatialD (f : V 4 → E) (z : V 4) (r : ℝ) (i : Fin 3) (w : V 3) : E :=
  fderiv ℝ f (point z r w) (spatial (e i))

lemma angular (hf : ContDiffAt ℝ 2 f (point z r w)) (i) (v : V 3) :
    fderiv ℝ (spatialD f z r i) w v =
      r • hess f (point z r w) (spatial v) (spatial (e i)) := by
  have d : HasFDerivAt (point z r) (r • spatial) w :=
    ((spatial.hasFDerivAt.sub_const (e 0)).const_smul r).const_add z
  have h := (dir_deriv hf (spatial (e i))).comp w d
  rw [show fderiv ℝ (spatialD f z r i) w = _ from h.fderiv]
  simp

lemma sum_space (F : V 4 →L[ℝ] E) :
    ∑ i, w i • F (spatial (e i)) = F (spatial w) := by
  simp_rw [← map_smul, ← map_sum, decomp]

/-- By the wave equation the cone derivative of `flux` is
an angular divergence of spatial derivatives. -/
lemma flux_turn (hf : Wave f (point z r w)) :
    deriv (fun t => flux f z t w) r =
      ∑ i, (fderiv ℝ (spatialD f z r i) w (w i • w - e i) +
        (2 * w i) • spatialD f z r i w) := by
  rw [flux_deriv hf.cd, hf.hess_time, Finset.sum_add_distrib]
  congr 1
  · simp_rw [angular hf.cd, ← Finset.smul_sum, map_sub, sub_apply, map_smul, smul_apply,
      Finset.sum_sub_distrib, sum_space]
  · simp_rw [spatialD, mul_smul, ← Finset.smul_sum, sum_space]

lemma flux_constant
    (h : ∀ w, rad w = 1 → Wave f (point z r w)) :
    HasDerivAt (fun t => ∫ w, flux f z t w ∂roundArea 3) 0 r := by
  have hd := hasDerivAt_setIntegral_compact (μ := roundArea 3)
    (isCompact_rad_eq (n := 3) 1) (f := flux f z) (x := r) (by
      intro w hw
      have a := (h w hw).cd
      have b : ContDiffAt ℝ 1 (fun p : ℝ × V 3 => point z p.1 p.2) (r,w) := by
        unfold point
        fun_prop
      have c : ContDiffAt ℝ 1 (fun p : ℝ × V 3 => spatial p.2 + e 0) (r,w) := by fun_prop
      exact ((a.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp (r,w) (f := fun p => point z p.1 p.2) b).add
        (contDiffAt_fst.smul (((a.fderiv_right le_rfl).comp (r,w) (f := fun p => point z p.1 p.2) b).clm_apply
          c)))
  rw [Measure.restrict_eq_self_of_ae_mem (s := {x | rad x = 1}) Round.ae_unit] at hd
  suffices (∫ w, deriv (fun t => flux f z t w) r ∂roundArea 3) = 0 from this ▸ hd
  refine Eq.trans (integral_congr_ae ?_) (integral_turn (F := spatialD f z r) ?_)
  · exact Round.ae_unit.mono fun w hw => flux_turn (h w hw)
  · intro i w hw
    have a : ContDiffAt ℝ 1 (point z r) w := by unfold point; fun_prop
    exact (((h w hw).cd.fderiv_right le_rfl).comp _ a).clm_apply contDiffAt_const

lemma point_coord (z : V 4) (r : ℝ) (w : V 3) :
    point z r w = tx (z 0 - r) (sp z + r • w) := by
  change z + r • (tx 0 w - e 0) = _
  ext i; cases i using Fin.cases <;> simp [e, sp_apply, sub_eq_add_neg]

lemma point_wedge (hz : |z 0| < rad (sp z))
    (hr : r ∈ uIcc 0 (z 0)) (hw : rad w = 1) :
    |point z r w 0| < rad (sp (point z r w)) := by
  rw [point_coord, tx_zero, sp_tx]
  have : |z 0 - r| + |r| = |z 0| := by
    rcases mem_uIcc.mp hr with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.2), abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h.1), abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]
      ring
  have h := (abs_le.mp (abs_rad_sub_rad_le (sp z + r • w) (sp z))).1
  rw [add_sub_cancel_left, rad_smul, hw, mul_one] at h
  linarith

lemma shift_ne (hz : |z 0| < rad (sp z)) (hw : rad w = 1) :
    sp z + z 0 • w ≠ 0 := by
  have := point_wedge hz right_mem_uIcc hw
  simpa [point_coord, rad_pos_iff] using this

/-- Wave values in the spacelike wedge are determined by two
traces on the punctured initial slice (Kirchhoff). -/
lemma representation [CompleteSpace E] (h : ∀ y : V 4, |y 0| < rad (sp y) → Wave f y)
    (hz : |z 0| < rad (sp z)) :
    echo (baseData f) z = f z := by
  let I r := ∫ w, flux f z r w ∂roundArea 3
  have const : I (z 0) = I 0 := by
    have := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := uIcc 0 (z 0)) (f := I) (f' := fun _ => 0)
      (fun r hr => (flux_constant fun _ hw => h _ (point_wedge hz hr hw)).hasDerivWithinAt)
      (C := 0) (by simp) left_mem_uIcc right_mem_uIcc
    simpa [sub_eq_zero] using this
  trans (4 * Real.pi)⁻¹ • I (z 0)
  · unfold echo I
    congr 1
    apply integral_congr_ae
    filter_upwards [Round.ae_unit] with w hw
    rw [flux, point_coord, sub_self]
    have hd := (h _ (point_wedge hz right_mem_uIcc hw)).cd.differentiableAt (by decide)
    rw [point_coord, sub_self] at hd
    dsimp only [shell, baseData]
    rw [show fderiv ℝ (fun y => f (tx 0 y)) _ = _ from
      (hd.hasFDerivAt.comp _ spatial.hasFDerivAt).fderiv]
    rw [add_comm (spatial w) (e 0), map_add]
    rfl
  rw [const]
  simp only [I, flux, point, zero_smul, add_zero, integral_const, Round.area_three_real]
  rw [inv_smul_smul₀ (by positivity)]

/-! ## Continuity through high derivatives -/

section compact

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K]

def mean (μ : Measure K) [IsFiniteMeasure μ] : C(K, E) →L[ℝ] E := by
  have hint (f : C(K, E)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let L : C(K, E) →ₗ[ℝ] E :=
    { toFun := fun f => ∫ w, f w ∂μ
      map_add' := fun f g => integral_add (hint f) (hint g)
      map_smul' := fun c f => integral_smul c f }
  refine L.mkContinuous (μ.real univ) fun f => ?_
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (.of_forall fun w => f.norm_coe_le_norm w)

end compact

variable {ι : Type} {l : Filter ι} {n : ℕ∞ω}

/-- Joint jet convergence passes through integration against a
compactly supported finite measure. -/
lemma tends_integral {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {x : X} {μ : Measure Y} [IsFiniteMeasure μ] {s : Set Y}
    (hs : IsCompact s) (hae : ∀ᵐ y ∂μ, y ∈ s)
    {f : ι → X × Y → E} {g : X × Y → E}
    (h : ∀ y ∈ s, TendsCAt n l f g (x,y)) (hn : n ≠ ω) :
    TendsCAt n l (fun i x => ∫ y, f i (x,y) ∂μ) (fun x => ∫ y, g (x,y) ∂μ) x := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let ν := Measure.comap (Subtype.val : s → Y) μ
  let j : C(s, Y) := ⟨_, continuous_subtype_val⟩
  have eq {u : X × Y → E} {x}
      (hu : ∀ y ∈ s, ContinuousAt u (x,y)) :
      mean ν (ContinuousMap.mkD (fun y => u (x,j y)) 0) = ∫ y, u (x,y) ∂μ := by
    have hc : Continuous (fun y : s => u (x,j y)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (hu (j y) y.property).comp (f := fun y => (x, j y))
          (continuousAt_const.prodMk_nhds j.continuous.continuousAt)
    rw [ContinuousMap.mkD_of_continuous hc]
    change ∫ y : s, u (x,y.val) ∂ν = _
    exact (integral_subtype_comap hs.measurableSet (fun y => u (x,y))).trans
      (by rw [Measure.restrict_eq_self_of_ae_mem hae])
  refine ((TendsCAt.mkD (γ := j) (fun y => h y y.property) hn).clm (mean ν)).congr ?_ ?_
  · have e : ∀ᶠ q in l ×ˢ 𝓝 x, ∀ y ∈ s, ContinuousAt (f q.1) (q.2,y) := by
      apply hs.eventually_all
      intro y hy
      have := (h y hy).eventually_continuousAt
      rw [nhds_prod_eq] at this
      exact tendsto_prodAssoc.eventually this
    exact e.mono fun _ hq => eq hq
  · have e : ∀ᶠ a in 𝓝 x, ∀ y ∈ s, ContinuousAt g (a,y) :=
      hs.eventually_forall_of_forall_eventually fun y hy => (h y hy).eventually_continuousAt₀
    exact e.mono fun _ hq => eq hq

end Kirchhoff

namespace Kirchhoff

open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} {l : Filter ι} {n : ℕ∞ω} {a : V 3 → E × E}
    {z : V 4}

lemma tends_shell {A : ι → V 3 → E × E} {w : V 3}
    (h : TendsCAt (n+1) l A a (sp z + z 0 • w)) :
    TendsCAt n l (fun i => shell (A i)) (shell a) (z,w) := by
  have t := (tendsCAt_fst (n := n) (l := l) (p := (z,w))).apply 0
  have i := (tendsCAt_fst.clm (spCLM 3)).add (t.smul tendsCAt_snd)
  have b := i.andThen (h.of_le (self_le_add_right _ _))
  exact b.fst.add (t.smul (b.snd.add
    ((i.andThen (h.fst.fderiv_right le_rfl)).clm_apply tendsCAt_snd)))

lemma tends_echo {A : ι → V 3 → E × E}
    (h : ∀ x ≠ 0, TendsCAt (n+1) l A a x)
    (hz : |z 0| < rad (sp z)) (hn : n ≠ ω) :
    TendsCAt n l (fun i => echo (A i)) (echo a) z :=
  (tendsCAt_fixed (c := (4 * Real.pi)⁻¹)).smul (tends_integral (isCompact_rad_eq 1)
    Round.ae_unit (fun _ hw => tends_shell (h _ (shift_ne hz hw))) hn)

/-! ## Linearity and scaling -/

lemma echo_zero : echo (0 : V 3 → E × E) = 0 := by
  ext; simp [echo, shell]

lemma echo_smul (s : ℝ) : echo (s • a) z = s • echo a z := by
  rw [echo, echo, smul_comm s, ← integral_smul s]
  congr 1
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only [shell, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
  rw [show fderiv ℝ (fun y => s • (a y).1) = _ from
    fderiv_const_smul_field (f := fun y => (a y).1) s, Pi.smul_apply, smul_apply]
  module

def WaveReady (a : V 3 → E × E) : Prop :=
  ∀ x ≠ 0, ContDiffAt ℝ 1 a x

lemma WaveReady.diff (h : WaveReady a) {x} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y => (a y).1) x :=
  (h _ hx).fst.differentiableAt one_ne_zero

lemma WaveReady.integrable (h : WaveReady a) (hz : |z 0| < rad (sp z)) :
    Integrable (fun w => shell a (z,w)) (roundArea 3) := by
  apply Round.integrable
  intro w hw
  have t := tends_shell (z := z) (w := w) (n := 0) (l := pure ())
    (by simpa only [zero_add] using (h _ (shift_ne hz hw)).tendsCAt)
  exact (t.contDiffAt.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

lemma echo_sub {b} (ha : WaveReady a) (hb : WaveReady b) (hz : |z 0| < rad (sp z)) :
    echo (a - b) z = echo a z - echo b z := by
  rw [echo, echo, echo, ← smul_sub]
  congr 1
  refine Eq.trans (integral_congr_ae ?_) (integral_sub (ha.integrable hz) (hb.integrable hz))
  filter_upwards [Round.ae_unit] with w hw
  dsimp only [shell, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
  have hx := shift_ne hz hw
  rw [fderiv_fun_sub (ha.diff hx) (hb.diff hx), sub_apply]
  module

def zoom (a : V 3 → E × E) (R : ℝ) (y : V 3) :=
  ((a (R • y)).1, R • (a (R • y)).2)

variable {R : ℝ}

lemma WaveReady.zoom (ha : WaveReady a) (hr : 0 < R) : WaveReady (zoom a R) := by
  intro y hy
  have c := (ha _ (smul_ne_zero hr.ne' hy)).comp y (contDiffAt_id.const_smul R)
  exact c.fst.prodMk (c.snd.const_smul R)

lemma echo_zoom (ha : WaveReady a) (hz : |z 0| < rad (sp z)) (hr : 0 < R) :
    echo (zoom a R) z = echo a (R • z) := by
  rw [echo, echo]
  congr 1
  apply integral_congr_ae
  filter_upwards [Round.ae_unit] with w hw
  dsimp only [shell, zoom, Pi.smul_apply, smul_eq_mul]
  have hx := smul_ne_zero hr.ne' (shift_ne hz hw)
  have d := (ha.diff hx).hasFDerivAt.comp _ ((hasFDerivAt_id _).const_smul R)
  rw [show fderiv ℝ (fun y => (a (R • y)).1) _ = _ from d.fderiv, sp_smul, mul_smul, ← smul_add]
  simp
  module

end Kirchhoff

namespace Radiation

/-! ## Flat conformal pullback -/

open Static

local notation "ρ" z:max => rad (sp z)
local notation "Y" z:max => z 0
local notation "M" => Ξ 0

variable {x : V 4} {R : ℝ} {f : Met}

lemma y_eq (hx : x ∈ pier) :
    Far.y x = (ρ x)⁻¹ * Y x := by
  simp [Far.y, Far.t, Real.exp_neg, Real.exp_log (rad_pos_iff.mpr hx.1)]

lemma y_dil (hr : 0 < R) (hx : x ∈ channel) :
    Far.y (dil R x) = R⁻¹ * Far.y x := by
  rw [y_eq (channel_pier (dil_channel hr hx)), y_eq (channel_pier hx),
    dil_zero, sp_dil, rad_smul, abs_of_pos hr, mul_inv, mul_assoc]

lemma y_ne (hx : x ∈ channel) : Far.y x ≠ 0 := by
  rw [y_eq (channel_pier hx)]
  exact mul_ne_zero (inv_ne_zero (rad_pos_iff.mpr hx.1).ne') hx.2.1.ne'

lemma rad_cd (hx : x ∈ pier) :
    ContDiffAt ℝ ∞ (fun z => ρ z) x :=
  (contDiffAt_rad hx.1).comp _ contDiff_sp.contDiffAt

lemma y_cd (hx : x ∈ channel) :
    ContDiffAt ℝ ∞ Far.y x := by
  have h := ((rad_cd (channel_pier hx)).inv (rad_pos_iff.mpr hx.1).ne').mul
    (show ContDiffAt ℝ ∞ (fun x => Y x) x by fun_prop)
  exact h.congr_of_eventuallyEq (Eventually.mono (isOpen_channel.mem_nhds hx)
    fun _ hx => y_eq (channel_pier hx))

/-- Conformal pullback of a Cartesian tensor in the flat gauge. -/
def shore (f : Met) : Met :=
  fun x => Far.y x ^ 2 • Coord.pullback M f x

lemma shore_symm (h : (f (M x)).IsSymm) : (shore f x).IsSymm :=
  (h.pull _).smul _

variable [Static.API]

lemma facts (hx : x ∈ channel) : InteriorFacts 0 x :=
  (zone_pier (channel_pier hx)).interiorFacts hx.2.1

lemma cart_cd (hx : x ∈ channel) :
    ContDiffAt ℝ ∞ M x :=
  (facts hx).Ξ_smooth.cd

omit [Static.API] in
lemma cd_pull {n : ℕ∞ω} {p : Mat 4 4 × Mat 4 4} :
    ContDiffAt ℝ n (fun p => pull p.1 p.2) p := by
  have t := (show ContDiffAt ℝ n Prod.snd p from contDiffAt_snd)
  have f := (show ContDiffAt ℝ n Prod.fst p from contDiffAt_fst)
  exact (t.matrix_transpose.matrix_mul f).matrix_mul t

lemma tends_shore {n : ℕ∞ω} {ι : Type} {l : Filter ι} {F : ι → Met} (hx : x ∈ channel) (hn : n ≤ ∞)
    (hf : TendsCAt n l F f (M x)) :
    TendsCAt n l (fun R => shore (F R)) (shore f) x := by
  have t := (((cart_cd hx).of_le hn).tendsCAt.andThen hf).prodMk
    ((((cart_cd hx).jacmat (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).of_le hn).tendsCAt)
  exact (((y_cd hx).of_le hn).pow 2).tendsCAt.smul
    (t.post cd_pull)

lemma cart_dil (hr : 0 < R) (hx : x ∈ channel) :
    M (dil R x) = R • M x := by
  simpa only [mul_zero] using (facts hx).Ξ_dil hr

lemma shore_scale (hr : 0 < R) (hx : x ∈ channel) (f : Met) :
    Coord.pullback (dil R) (shore f) x = shore (fun z => f (R • z)) x := by
  unfold Coord.pullback shore
  rw [smul_pull, y_dil hr hx]
  change _ • Coord.pullback (dil R) (Coord.pullback M f) x = _
  have dd : DifferentiableAt ℝ (dil R) x :=
    (by fun_prop : DifferentiableAt ℝ (fun x => Y x) x).tx
      (differentiable_sp.differentiableAt.const_smul R)
  have eq : M ∘ dil R =ᶠ[𝓝 x] R • M :=
    Eventually.mono (isOpen_channel.mem_nhds hx) fun _ hx => cart_dil hr hx
  rw [← Coord.pullback_comp ((cart_cd (dil_channel hr hx)).differentiableAt (by simp)) dd,
    (Coord.pullback_congr eq f).self_of_nhds]
  unfold Coord.pullback
  have ej : jacmat (R • M) x = R • jacmat M x := by
    ext
    simp only [jacmat_apply, pd_const_smul, Pi.smul_apply, Matrix.smul_apply]
  rw [ej, Pi.smul_apply, pull_smul, smul_smul, ← mul_pow, mul_comm _ R,
    mul_inv_cancel_left₀ hr.ne']

/-! ## Regularity through zero

Put `U = Y • M`, the regular numerator of the Cartesian coordinates.
For a homogeneous tensor f of degree −1, the pulled tensor in
unphysical scale becomes

`ρ⁻² (Y f(U)[dU,dU] - dY f(U)[U,dU] - ... + dY dY f(U)[U,U] / Y)`

so a regular extension follows given the double-radial cancellation.
We use the extension, not `shore` itself, at and through scri.
-/

def numerator (x : V 4) : V 4 :=
  tx ((1 - Y x / 2) * ρ x) ((1 + Y x / 2) • sp x)

def drift (x : V 4) : V 4 :=
  tx (-(ρ x) / 2) ((2⁻¹ : ℝ) • sp x)

lemma numerator_eq (hx : x ∈ channel) : numerator x = Y x • M x := by
  rw [numerator, API.Ξ_flat (zone_pier (channel_pier hx)) hx.2.1, ← tx_smul, smul_smul]
  have := hx.2.1
  congr 1
  · field_simp
  · congr 1
    field_simp

/- Cartesian wedge. -/

def margin (z : V 4) : ℝ := (ρ z)^2 - (z 0)^2

omit [Static.API] in
lemma margin_numerator (x : V 4) :
    margin (numerator x) = 2 * Y x * (ρ x)^2 := by
  rw [margin, numerator, sp_tx, rad_smul, tx_zero, mul_pow, sq_abs]
  ring

omit [Static.API] in
lemma numerator_wedge (hx : x ∈ pier) :
    |numerator x 0| ≤ ρ (numerator x) ∧ 0 < ρ (numerator x) := by
  have hp := hx.2.1
  have hr := rad_pos_iff.mpr hx.1
  rw [numerator, tx_zero, sp_tx, rad_smul, abs_mul,
    abs_of_pos hr, abs_of_pos (show 0 < 1 + Y x / 2 by positivity)]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hr.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · positivity

lemma cart_wedge (hx : x ∈ channel) : |M x 0| < ρ (M x) := by
  have hp := hx.2.1
  have hr := rad_pos_iff.mpr hx.1
  rw [API.Ξ_flat (zone_pier (channel_pier hx)) hp, tx_zero, sp_tx, rad_smul, abs_mul,
    abs_of_pos hr, abs_of_pos (show 0 < 1 / Y x + 1/2 by positivity)]
  apply mul_lt_mul_of_pos_right _ hr
  exact abs_lt.mpr ⟨by linarith [one_div_pos.mpr hp], by linarith⟩

omit [Static.API] in
lemma numerator_cd (hx : x ∈ pier) :
    ContDiffAt ℝ ∞ numerator x :=
  (((contDiffAt_const.sub ((by fun_prop : ContDiffAt ℝ ∞ (fun x => Y x) x).div_const _)).mul
    (rad_cd hx))).tx ((contDiffAt_const.add
      ((by fun_prop : ContDiffAt ℝ ∞ (fun x => Y x) x).div_const _)).smul contDiff_sp.contDiffAt)

omit [Static.API] in
lemma drift_cd (hx : x ∈ pier) :
    ContDiffAt ℝ ∞ drift x :=
  ((rad_cd hx).neg.div_const _).tx ((contDiffAt_const (c := (2⁻¹ : ℝ))).smul contDiff_sp.contDiffAt)

lemma d_num (hx : x ∈ channel) (v : V 4) :
    fderiv ℝ numerator x v = Y x • fderiv ℝ M x v + v 0 • M x := by
  have eq : numerator =ᶠ[𝓝 x] (fun x => Y x • M x) :=
    Eventually.mono (isOpen_channel.mem_nhds hx) fun _ hx => numerator_eq hx
  rw [eq.fderiv_eq, show fderiv ℝ (fun x => Y x • M x) x = _ from
    ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.smul
    ((cart_cd hx).differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma cart_ray (hx : x ∈ channel) {s : ℝ} (hs : 0 < s)
    (hy : s • x ∈ channel) :
    M (s • x) = M x + (s - 1) • drift x := by
  rw [API.Ξ_flat (zone_pier (channel_pier hx)) hx.2.1,
    API.Ξ_flat (zone_pier (channel_pier hy)) hy.2.1,
    drift, ← tx_smul, ← tx_add, sp_smul, rad_smul, abs_of_pos hs, smul_smul, smul_smul,
    ← add_smul, Pi.smul_apply, smul_eq_mul]
  have := hx.2.1
  congr 1
  · field_simp; ring
  · congr 1
    field_simp
    ring

lemma cart_d (hx : x ∈ channel) :
    fderiv ℝ M x x = drift x := by
  have h : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have d₁ := (((cart_cd hx).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq
    _ h (one_smul ℝ _).symm
  have d₂ := (((hasDerivAt_id' (1 : ℝ)).sub_const 1).smul_const (drift x)).const_add (M x)
  rw [one_smul] at d₂
  apply d₁.unique
  apply d₂.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds zero_lt_one,
    h.continuousAt.eventually (isOpen_channel.mem_nhds (by simpa using hx))]
      with s hs hy
  exact cart_ray hx hs hy

structure Homogeneous (k : ℕ∞ω) (f : Met) (H : V 4 → ℝ) : Prop where
  order : k ≤ ∞
  cd {z} : |z 0| ≤ ρ z → 0 < ρ z → ContDiffAt ℝ k f z
  reg {z} : |z 0| ≤ ρ z → 0 < ρ z → ContDiffAt ℝ k H z
  cut {z} : |z 0| ≤ ρ z → 0 < ρ z →
    bil (f z) z z = margin z ^ 2 * H z
  degree {z} {R : ℝ} : |z 0| < ρ z → 0 < R → R • f (R • z) = f z

variable {k : ℕ∞ω} {H : V 4 → ℝ}

def through (f : Met) (H : V 4 → ℝ) (v w x : V 4) : ℝ :=
  let U := numerator x
  let d := fderiv ℝ numerator x
  (ρ x)⁻¹ ^ 2 *
    (Y x * bil (f U) (d v) (d w)
      - v 0 * bil (f U) U (d w) - w 0 * bil (f U) (d v) U
      + v 0 * w 0 * (4 * Y x * (ρ x)^4 * H U))

def resolved (f : Met) (H : V 4 → ℝ) : Met :=
  fun x => Matrix.of fun i j => through f H (Pi.single i 1) (Pi.single j 1) x

omit [Static.API] in
lemma bil_cd {f : Met} {v w : V 4 → V 4}
    (hf : ContDiffAt ℝ k f x) (hv : ContDiffAt ℝ k v x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun x => bil (f x) (v x) (w x)) x := by
  unfold bil
  exact hv.dotProduct (hf.matrix_mulVec hw)

omit [Static.API] in
lemma Homogeneous.through_cd (h : Homogeneous k f H) (v w) (hx : x ∈ pier) :
    ContDiffAt ℝ k (through f H v w) x := by
  obtain ⟨hw, hp⟩ := numerator_wedge hx
  have num := (numerator_cd hx).of_le h.order
  have r := (rad_cd hx).of_le h.order
  have y : ContDiffAt ℝ k (fun x => Y x) x := by fun_prop
  have d (a) : ContDiffAt ℝ k (fun x => fderiv ℝ numerator x a) x :=
    (((numerator_cd hx).fderiv_right (by simp : (∞ : ℕ∞ω)+1≤∞)).of_le h.order).clm_apply
      contDiffAt_const
  have g := (h.cd hw hp).comp _ num
  have lh := (h.reg hw hp).comp _ num
  exact ((r.inv (rad_pos_iff.mpr hx.1).ne').pow _).mul
    ((((y.mul (bil_cd g (d v) (d w))).sub
      (contDiffAt_const.mul (bil_cd g num (d w)))).sub
        (contDiffAt_const.mul (bil_cd g (d v) num))).add
          (contDiffAt_const.mul (((contDiffAt_const.mul y).mul (r.pow _)).mul lh)))

omit [Static.API] in
lemma Homogeneous.resolved_cd (h : Homogeneous k f H) (hx : x ∈ pier) :
    ContDiffAt ℝ k (resolved f H) x :=
  contDiffAt_matrix.mpr fun _ _ => h.through_cd _ _ hx

lemma Homogeneous.renorm (h : Homogeneous k f H) (hx : x ∈ channel) :
    Y x • f (numerator x) = f (M x) := by
  rw [numerator_eq hx, h.degree (cart_wedge hx) hx.2.1]

lemma Homogeneous.through_shore (h : Homogeneous k f H) (v w) (hx : x ∈ channel) :
    through f H v w x = bil (shore f x) v w := by
  rw [shore, smul_bil, Coord.bil_pullback, ← h.renorm hx, smul_bil,
    y_eq (channel_pier hx), jacmat_mulVec, jacmat_mulVec]
  obtain ⟨hw, hp⟩ := numerator_wedge (channel_pier hx)
  have hh := h.cut hw hp
  rw [margin_numerator] at hh
  unfold through
  dsimp only
  rw [d_num hx, d_num hx, numerator_eq hx]
  rw [numerator_eq hx] at hh
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right] at hh ⊢
  apply mul_left_cancel₀ hx.2.1.ne'
  linear_combination - (ρ x)⁻¹ ^ 2 * v 0 * w 0 * hh

lemma Homogeneous.agree (h : Homogeneous k f H) (hx : x ∈ channel) :
    resolved f H x = shore f x := by
  ext i j
  rw [resolved, Matrix.of_apply, h.through_shore _ _ hx, bil_single]

lemma Homogeneous.vanish (h : Homogeneous k f H) :
    ∃ F : V 4 → ℝ, (∀ x ∈ pier, ContDiffAt ℝ k F x) ∧
      ∀ x ∈ channel, bil (resolved f H x) x x = (x 0)^3 * F x := by
  refine ⟨fun x => (ρ x)⁻¹ ^ 2 * bil (f (numerator x)) (drift x) (drift x),
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hw, hp⟩ := numerator_wedge hx
    exact ((((rad_cd hx).of_le h.order).inv (rad_pos_iff.mpr hx.1).ne').pow _).mul
      (bil_cd ((h.cd hw hp).comp _ ((numerator_cd hx).of_le h.order))
        ((drift_cd hx).of_le h.order) ((drift_cd hx).of_le h.order))
  · rw [h.agree hx, shore, smul_bil, Coord.bil_pullback, y_eq (channel_pier hx),
      jacmat_mulVec, cart_d hx, ← h.renorm hx, smul_bil]
    ring

lemma Homogeneous.scale (h : Homogeneous k f H) (hx : x ∈ channel) (hr : 0 < R) :
    Coord.pullback (dil R) (resolved f H) x = R⁻¹ • resolved f H x := by
  rw [Coord.pullback, h.agree (dil_channel hr hx), h.agree hx]
  change Coord.pullback (dil R) (shore f) x = _
  rw [shore_scale hr hx, shore, shore]
  rw [Coord.pullback, Coord.pullback, ← h.degree (cart_wedge hx) hr, smul_pull]
  rw [smul_comm _ R, inv_smul_smul₀ hr.ne']

end Radiation

namespace Radiation

/-! ## Wave proxy from data proxy

The echo (Kirchhoff solution operator) gives a canonical proxy that
doesn't depend on scale. We also symmetrize it to simplify later use.
Linearity means differences are propagated by that same operator, so
the high and low difference estimates need no assumptions about any
equations for the proxy.
-/

open Kirchhoff

local notation "ρ" z:max => rad (sp z)

abbrev WaveData := V 3 → Mat 4 4 × Mat 4 4

variable {a b : WaveData} {R : ℝ} {x : V 4} {j : ℕ∞ω}

def proxy (a : WaveData) : Met :=
  shore (symmMat ∘ echo a)

lemma proxy_zero : proxy 0 = 0 := by
  funext x
  simp [proxy, echo_zero, shore, Coord.pullback, zero_pull]

variable [Static.API]

lemma proxy_tends {ι : Type} {l : Filter ι} {A : ι → WaveData}
    (hj : j ≤ ∞) (hx : x ∈ channel)
    (h : ∀ y ≠ 0, TendsCAt (j+1) l A a y) :
    TendsCAt j l (fun i => proxy (A i)) (proxy a) x :=
  tends_shore hx hj ((tends_echo h (cart_wedge hx)
    (lt_of_le_of_lt hj (by decide)).ne).clm symmMat)

lemma proxy_gap (ha : WaveReady a) (hb : WaveReady b) (hx : x ∈ channel) (s : ℝ) :
    proxy (s • (b - a)) x = s • (proxy b x - proxy a x) := by
  unfold proxy shore Coord.pullback
  rw [← smul_sub, smul_comm s, ← sub_pull]
  simp only [Function.comp_apply, echo_smul, echo_sub hb ha (cart_wedge hx), map_sub, map_smul, smul_pull]

lemma proxy_zoom (ha : WaveReady a) (hx : x ∈ channel) (hr : 0 < R) :
    proxy (zoom a R) x =
      Coord.pullback (Static.dil R) (proxy a) x := by
  rw [proxy, proxy, shore_scale hr hx]
  unfold shore Coord.pullback
  rw [Function.comp_apply, echo_zoom ha (cart_wedge hx) hr]
  rfl

lemma proxy_cd (hx : x ∈ channel) (h : ∀ y ≠ 0, ContDiffAt ℝ ∞ a y) :
    ContDiffAt ℝ ∞ (proxy a) x :=
  (proxy_tends (l := pure ()) le_rfl hx (fun y hy => (h y hy).tendsCAt)).contDiffAt

/-- Passing data estimates (on dilates) to conformal metric estimates. -/
lemma proxy_tracks {A : ℝ → WaveData} {F : ℝ → Met} {w : ℝ → ℝ}
    (hj : j ≤ ∞) (hx : x ∈ channel)
    (h : ∀ y ≠ 0, Tracks (j+1) atTop w A (zoom b) y)
    (ha : ∀ R, WaveReady (A R)) (hb : WaveReady b)
    (hf : ∀ R x, x ∈ channel → proxy (A R) x = F R x) :
    Tracks j atTop w F (fun R => Coord.pullback (Static.dil R) (proxy b)) x := by
  refine (proxy_tends (A := fun R => w R • (zoom b R - A R)) hj hx h).congr ?_ (by rw [proxy_zero])
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_snd.eventually (isOpen_channel.mem_nhds hx)] with p hp hx
  rw [proxy_gap (ha _) (hb.zoom hp) hx, hf _ _ hx, proxy_zoom hb hx hp]

/-! ### Combining wave and proxy -/

variable {f : Met} {H : V 4 → ℝ} {l k : ℕ}

omit [Static.API] in
lemma bottom {y : V 3} (hy : y ≠ 0) :
    |tx 0 y 0| < ρ (tx 0 y) := by
  simpa using rad_pos_iff.mpr hy

/-- Requirements on the Cartesian wave for this step. -/
structure WaveSpec (l : ℕ) (f : Met) (H : V 4 → ℝ) : Prop extends Homogeneous l f H where
  wave (z : V 4) : |z 0| < ρ z → Wave f z
  symm (z) : (f z).IsSymm

/-- Requirements on proxy data `(f₀,f₁)`, with `zoom` scaling
them as position and velocity. `baseData` is the target data.
-/
structure DataSpec (l k : ℕ) (f : Met) (a : WaveData) : Prop where
  smooth : ∀ y ≠ 0, ContDiffAt ℝ ∞ a y
  high : ∀ y ≠ 0, Tracks ((k : ℕ∞ω)+1) atTop w1 0 (zoom a) y
  low : ∀ y ≠ 0, Tracks ((l : ℕ∞ω)+1) atTop w3 (fun R => R⁻¹ • baseData f) (zoom a) y

omit [Static.API] in
lemma WaveSpec.baseData_ready (h : WaveSpec l f H) :
    WaveReady (baseData f) := by
  intro y hy
  have c := (h.wave _ (bottom hy)).cd
  have d : ContDiffAt ℝ 1 (tx 0) y := contDiffAt_const.tx contDiffAt_id
  exact ((c.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).prodMk (c.pd 0 le_rfl)).comp _ d

lemma WaveSpec.reproduce (h : WaveSpec l f H) (s : ℝ) (hx : x ∈ channel) :
    proxy (s • baseData f) x = s • resolved f H x := by
  have e : echo (baseData f) (Static.Ξ 0 x) = _ :=
    representation h.wave (cart_wedge hx)
  rw [h.agree hx]
  unfold proxy shore Coord.pullback
  rw [Function.comp_apply, echo_smul, e, map_smul,
    symmMat_of_isSymm (h.symm _), smul_pull, smul_comm]

omit [Static.API] in
lemma DataSpec.ready (h : DataSpec l k f a) : WaveReady a :=
  fun y hy => (h.smooth y hy).of_le (by decide)

lemma WaveSpec.profile (h : WaveSpec l f H) (ha : DataSpec l k f a) :
    WaveProfile l k (resolved f H) (proxy a) where
  cd := h.resolved_cd
  symm hx := by rw [h.agree hx]; exact shore_symm (h.symm _)
  scale := h.scale
  cd' hx := (proxy_cd hx ha.smooth).of_le (WithTop.coe_le_coe.mpr le_top)
  symm' _ := shore_symm (isSymm_symmMat _)
  high hx := proxy_tracks (WithTop.coe_le_coe.mpr le_top) hx ha.high
    (fun _ _ _ => contDiffAt_const) ha.ready (fun _ x _ => congrFun proxy_zero x)
  low hx := proxy_tracks (WithTop.coe_le_coe.mpr le_top) hx ha.low
    (fun R y hy => (h.baseData_ready y hy).const_smul R⁻¹)
    ha.ready (fun _ _ hx => h.reproduce _ hx)

end Radiation

namespace Covariance

open Coord

/-! ## Changing coordinates in the linearized equations

Use the finite perturbation `perturb = η + s f`, nonlinear pullback,
and first-order stationarity of Ricci.
-/

/-- Vary the second argument along a path when at s=0 there is no dependence. -/
lemma vary {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} {c : ℝ → E}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (0,c 0))
    (hc : DifferentiableAt ℝ c 0)
    (h0 : f 0 = 0)
    (h : HasDerivAt (fun s => f s (c 0)) 0 0) :
    HasDerivAt (fun s => f s (c s)) 0 0 := by
  have a := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ (c 0))) rfl).unique h
  have b := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hc.hasDerivAt) rfl).unique
      (show HasDerivAt (fun s => f 0 (c s)) 0 0 by rw [h0]; exact hasDerivAt_const _ _)
  have d := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).prodMk hc.hasDerivAt) rfl
  rw [show ((1 : ℝ), deriv c 0) = (1,0) + (0,deriv c 0) by simp, map_add, a, b, add_zero] at d
  exact d

/-! ## Cartesian wave perturbation -/

def perturb (f : Met) (s : ℝ) : Met :=
  fun z => eta 4 + s • f z

lemma perturb_zero (f : Met) : perturb f 0 = fun _ => eta 4 := by funext; simp [perturb]

def trace (f : Met) : Data :=
  fun y => (sliceMetric (f (tx 0 y)), (2⁻¹ : ℝ) • sliceMetric (pd 0 f (tx 0 y)))

structure LinearVac (f : Met) (z : V 4) : Prop where
  cd : ContDiffAt ℝ 3 f z
  symm (x) : (f x).IsSymm
  spatial (x j) : f x 0 j = 0
  ricci : HasDerivAt (fun s => Coord.ricci (perturb f s) z) 0 0

variable {f : Met} {z : V 4} {s : ℝ} {y : V 3}

lemma LinearVac.reg (h : LinearVac f z) :
    ContDiffAt ℝ 3 (Function.uncurry (perturb f)) (0,z) :=
  contDiffAt_const.add (contDiffAt_fst.smul (h.cd.comp (0,z) contDiffAt_snd))

lemma LinearVac.base (_h : LinearVac f z) : Sliced (perturb f 0 z) := by
  rw [perturb_zero]
  exact sliced_eta 4

lemma LinearVac.perturb_symm (h : LinearVac f z) (s x) :
    (perturb f s x).IsSymm :=
  (sliced_eta 4).isSymm.add ((h.symm x).smul _)

lemma LinearVac.near (h : LinearVac f z) :
    ∀ᶠ p : ℝ × V 4 in 𝓝 (0,z),
      IsMetricAt 2 (perturb f p.1) p.2 ∧ Sliced (perturb f p.1 p.2) := by
  have a := h.reg.continuousAt.eventually h.base.eventually_symm
  filter_upwards [a, h.reg.eventually (by decide)] with p hp hc
  have s := hp (h.perturb_symm _ _)
  exact ⟨⟨(hc.comp p.2 (contDiffAt_const (c := p.1) |>.prodMk contDiffAt_id)).of_le (by decide),
    Eventually.of_forall fun _ => h.perturb_symm _ _, s.det_ne⟩, s⟩

lemma LinearVac.pd_spatial (h : LinearVac f z) (i j) :
    pd i f z 0 j = 0 := by
  rw [← pd_matrix_elem (h.cd.differentiableAt (by decide))]
  simp only [h.spatial, pd_const]

abbrev e (i : Fin 4) : V 4 := Pi.single i 1

lemma LinearVac.bil_time (h : LinearVac f z) (s) (w : V 4) :
    bil (perturb f s z) (e 0) w = -w 0 := by
  rw [bil, single_one_dotProduct]
  simp [perturb, Matrix.mulVec, dotProduct, h.spatial, eta_apply]

lemma LinearVac.normal (h : LinearVac f z) (hs : Sliced (perturb f s z)) :
    sliceNormal (perturb f s z) = e 0 := by
  have u : bil (perturb f s z) (e 0) (e 0) = -1 := by rw [h.bil_time]; simp [e]
  refine (hs.sliceNormal_unique ⟨by rw [u]; norm_num, ?_⟩ u ?_).symm
  · simp [e]
  · intro w hw
    rw [h.bil_time, hw, neg_zero]

lemma d_perturb (f z s i) :
    fderiv ℝ (perturb f s) z (e i) = s • pd i f z :=
  (pd_const_add (eta 4)).trans (pd_const_smul s)

lemma acc_perturb [SecondAPI] (f y s i j) :
    acc (perturb f s) (tx 0) y i j =
      christApply (perturb f s) (tx 0 y) (e i.succ) (e j.succ) := by
  rw [acc_tx]
  funext k
  simp [christApply, e, Pi.single_apply]

lemma LinearVac.data [CurvatureAPI] [SecondAPI] (h : LinearVac f (tx 0 y))
    (hm : IsMetricAt 1 (perturb f s) (tx 0 y)) (hs : Sliced (perturb f s (tx 0 y))) :
    sliceData (perturb f s) 0 y = (1,0) + s • trace f y := by
  apply Prod.ext <;> ext i j
  · simp [sliceData, trace, sliceMetric_apply, perturb, eta_apply, Matrix.one_apply]
  · simp only [sliceData, second, Matrix.of_apply, trace, Prod.snd_add, Prod.smul_snd, zero_add,
      Matrix.smul_apply, sliceMetric_apply, smul_eq_mul]
    rw [h.normal hs, acc_perturb, hm.bil_christApply, d_perturb, d_perturb, d_perturb]
    simp only [e, bil_single, Matrix.smul_apply, h.pd_spatial, smul_eq_mul]
    ring

/-! ## Transport by family of coordinate maps -/

/-- At x in the model chart, the Cartesian wave is seen through the
varying map Ψ to Cartesian coordinates. -/
structure View (f : Met) (Ψ : ℝ → Map4) (g : ℝ → Met) (x : V 4) : Prop where
  linear_vac : LinearVac f (Ψ 0 x)
  cd : ContDiffAt ℝ 3 (Function.uncurry Ψ) (0,x)
  jac : (jacmat (Ψ 0) x).det ≠ 0
  agree : ∀ᶠ p : ℝ × V 4 in 𝓝 (0,x),
    g p.1 p.2 = pullback (Ψ p.1) (perturb f p.1) p.2

variable {x : V 4} {Ψ : ℝ → Map4} {g : ℝ → Met}

namespace View

lemma path (h : View f Ψ g x) :
    DifferentiableAt ℝ (fun s => Ψ s x) 0 :=
  (h.cd.comp 0 (contDiffAt_id.prodMk (contDiffAt_const (c := x)))).differentiableAt (by decide)

lemma smooth (h : View f Ψ g x) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 (Ψ s) x := by
  have t : Tendsto (fun s : ℝ => (s,x)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually (h.cd.eventually (by decide))] with s hs
  exact hs.comp x ((contDiffAt_const (c := s)).prodMk contDiffAt_id)

lemma jac_cd (h : View f Ψ g x) :
    ContDiffAt ℝ 2 (fun s => jacmat (Ψ s) x) 0 := by
  apply contDiffAt_matrix.mpr
  intro i j
  simp_rw [jacmat_apply, pd]
  exact contDiffAt_pi.mp ((h.cd.fderiv (g := fun _ => x) contDiffAt_const le_rfl).clm_apply
    (contDiffAt_const (c := e j))) i

lemma germ (h : View f Ψ g x) :
    ∀ᶠ s in 𝓝 (0 : ℝ), g s =ᶠ[𝓝 x] pullback (Ψ s) (perturb f s) := by
  have h := h.agree
  rw [nhds_prod_eq] at h
  exact h.curry

lemma diff_pull (A B : Mat 4 4) : DifferentiableAt ℝ (fun M => pull M B) A :=
  ((differentiableAt_const _).matrix_mul differentiableAt_id).matrix_mul (differentiableAt_const _)

lemma ricci [CurvatureAPI] (h : View f Ψ g x) :
    HasDerivAt (fun s => Coord.ricci (g s) x) 0 0 := by
  let R s (y : V 4 × Mat 4 4) := pull (Coord.ricci (perturb f s) y.1) y.2
  let c s := (Ψ s x, jacmat (Ψ s) x)
  have cd := ricci_cd (k := 1) h.linear_vac.reg h.linear_vac.base.det_ne
  have d : HasDerivAt (fun s => R s (c s)) 0 0 := by
    apply vary _ (h.path.prodMk (h.jac_cd.differentiableAt (by decide)))
    · funext; simp [R, perturb_zero, ricci_const, zero_pull]
    · have := (diff_pull _ (c 0).2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h.linear_vac.ricci
      rw [map_zero] at this
      exact this
    · have dc := cd.comp (0,c 0) (f := fun p => (p.1,p.2.1))
        (contDiffAt_fst.prodMk contDiffAt_snd.fst)
      exact ((contDiffAt_snd.snd.matrix_transpose.matrix_mul dc).matrix_mul
        contDiffAt_snd.snd).differentiableAt one_ne_zero
  apply d.congr_of_eventuallyEq
  have t := (continuousAt_id.prodMk h.path.continuousAt).eventually h.linear_vac.near
  filter_upwards [t, h.germ, h.smooth,
    h.jac_cd.continuousAt.matrix_det.eventually_ne h.jac] with s hm eq hs hd
  exact (ricci_congr eq).trans (hm.1.ricci_pullback hs hd)

lemma data [CurvatureAPI] [SecondAPI] (h : View f Ψ g (tx 0 y))
    (fix : ∀ᶠ p : ℝ × V 3 in 𝓝 (0,y), Ψ p.1 (tx 0 p.2) = tx 0 p.2)
    (pos : 0 < jacmat (Ψ 0) (tx 0 y) 0 0) :
    HasDerivAt (fun s => sliceData (g s) 0 y) (trace f y) 0 := by
  have d := ((hasDerivAt_id' (0 : ℝ)).smul_const (trace f y)).const_add (1,0)
  rw [one_smul] at d
  apply HasDerivAt.congr_of_eventuallyEq d
  have linear_vac := h.linear_vac
  rw [show Ψ 0 (tx 0 y) = _ from fix.self_of_nhds] at linear_vac
  have t := (continuousAt_id.prodMk (continuousAt_const (y := tx 0 y))).eventually linear_vac.near
  rw [nhds_prod_eq] at fix
  filter_upwards [t, h.germ, h.smooth, fix.curry,
    (h.jac_cd.matrix_elem 0 0).continuousAt.eventually (lt_mem_nhds pos)] with s hm eq hs hf hp
  have m := hm.1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  exact (sliceData_congr eq).trans ((sliceData_pullback m hm.2 (hs.of_le (by decide)) hf hp).trans
    (linear_vac.data m hm.2))

end View
end Covariance

/-! ## Perturbed coordinates -/

namespace Transmission
open Radiation Covariance Coord
variable [Static.API] {x : V 4}

lemma physical (hx : x ∈ channel) (s : ℝ) (f : Met) :
    Far.phys (Static.h 0 + s • shore f) x =
      pullback (Static.Ξ 0) (perturb f s) x := by
  rw [Far.phys, Pi.add_apply, smul_add]
  change Far.phys (Static.h 0) x + _ = _
  rw [← (facts hx).pull_Ξ, Pi.smul_apply, shore, smul_comm _ s,
    inv_pow, inv_smul_smul₀ (pow_ne_zero _ (y_ne hx))]
  simp only [pullback, perturb, Static.API.iso_flat, add_pull, smul_pull]

/-- Perturbation by an arbitrary displacement fixing the initial hypersurface. -/
structure Shift (f γ : Met) (φ : ℝ → Map4) (g : ℝ → Met) : Prop where
  linear_vac {z : V 4} : |z 0| < rad (sp z) → LinearVac f z
  base {x : V 4} : x ∈ channel → φ 0 x = x
  fix {y : V 3} : y ≠ 0 → ∀ᶠ p : ℝ × V 3 in 𝓝 (0,y), φ p.1 (tx 2 p.2) = tx 2 p.2
  cd {x : V 4} : x ∈ channel → ContDiffAt ℝ 4 (Function.uncurry φ) (0,x)
  shore_eq {x : V 4} : x ∈ channel → γ x = shore f x
  look {x : V 4} : x ∈ channel → ∀ᶠ p : ℝ × V 4 in 𝓝 (0,x),
    g p.1 p.2 = pullback (φ p.1) (Far.phys (Static.h 0 + p.1 • γ)) p.2

/-- Composite map from ramp coordinates to wave coordinates. -/
def sync (G : ℝ) (φ : ℝ → Map4) (s : ℝ) : Map4 :=
  (Static.Ξ 0 ∘ φ s) ∘ ramp 0 G

namespace Shift
variable {f γ : Met} {φ : ℝ → Map4} {g : ℝ → Met}
  (h : Shift f γ φ g) {G : ℝ} (hG : G ∈ Ioo 0 1)

include h hG

lemma start (hx : x ∈ tube G) : sync G φ 0 =ᶠ[𝓝 x] coord 0 G := by
  filter_upwards [(coneSlab_open _ _).mem_nhds hx] with x hx
  simp only [sync, Function.comp_apply, h.base (ramp_channel hG hx), coord]

lemma view (hx : x ∈ tube G) :
    View f (sync G φ) (fun s => pullback (ramp 0 G) (g s)) x := by
  have r := ramp_flat hG.1 hG.2.le hx
  have hy := ramp_channel hG hx
  have a : ContDiffAt ℝ 4 (fun p : ℝ × V 4 => (p.1, ramp 0 G p.2)) (0,x) :=
    contDiffAt_fst.prodMk (((ramp_cd G r.outer).of_le (by decide : (4 : ℕ∞ω) ≤ ∞)).comp
      ((0 : ℝ),x) contDiffAt_snd)
  have b := (h.cd hy).comp (0,x) a
  have hm : φ 0 (ramp 0 G x) ∈ channel := by rw [h.base hy]; exact hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.start hG hx).self_of_nhds]
    exact h.linear_vac (cart_wedge hy)
  · refine ContDiffAt.of_le ?_ (by decide : (3 : ℕ∞ω) ≤ 4)
    exact ((cart_cd hm).of_le (by decide : (4 : ℕ∞ω) ≤ ∞)).comp (0,x) (f := fun p => φ p.1 (ramp 0 G p.2)) b
  · rw [(h.start hG hx).jacmat_eq]
    exact r.coord_det
  · filter_upwards [
      a.continuousAt.eventually (h.look hy),
      a.continuousAt.eventually ((h.cd hy).eventually (by decide)),
      b.continuousAt.eventually (isOpen_channel.mem_nhds hm),
      continuousAt_snd.eventually r.eventually] with p hp hc hy rp
    change φ p.1 (ramp 0 G p.2) ∈ channel at hy
    have dc : DifferentiableAt ℝ (φ p.1) (ramp 0 G p.2) :=
      (hc.comp _ ((contDiffAt_const (c := p.1)).prodMk contDiffAt_id)).differentiableAt (by decide)
    have dm := (cart_cd hy).differentiableAt (by simp)
    rw [sync, pullback_comp (dm.comp _ dc) (ramp_diff G rp.outer), pullback, hp, pullback]
    rw [pullback, pullback_comp dm dc, pullback, ← physical hy]
    simp only [Far.phys, Pi.add_apply, Pi.smul_apply, h.shore_eq hy]

omit hG in
lemma transmit [CurvatureAPI] [SecondAPI] (b : Bass)
    (init : ∀ y ≠ 0, trace f y = (Plane.data 0 b.B - Data.euclidean) y) :
    Radiation b g where
  ricci hG hx := (h.view hG hx).ricci
  trace {G y} hG hy := by
    have hx : tx 0 y ∈ tube G := by
      refine ⟨?_, by simpa⟩
      rw [tx_zero]
      exact ⟨by linarith [hG.1], by linarith [hG.1]⟩
    rw [← init y hy]
    refine (h.view hG hx).data ?_ ?_
    · filter_upwards [h.fix hy, continuousAt_snd.eventually_ne hy] with p hp hy
      have hr : ramp 0 G (tx 0 p.2) = tx 2 p.2 := by
        rw [ramp_bottom, Static.bottom, Static.API.F_flat]
      rw [sync, Function.comp_apply, Function.comp_apply, hr, hp, ← hr]
      exact coord_bottom G (Static.outer_zero.mpr hy)
    · rw [(h.start hG hx).jacmat_eq]
      exact (ramp_flat hG.1 hG.2.le hx).coord_pos

end Shift
end Transmission

/-! ## Data estimates

Proxy data: subtract the flat and mass contributions from actual data,
convert second fundamental form to time derivative, pad to spacetime
matrices. `data_estimates` derives the comparison estimates from `Bass`.
-/

namespace Input

open Radiation Plane
open Kirchhoff (baseData zoom)

abbrev Item := Mat 3 3 × Mat 3 3

def lift : Item →L[ℝ] Mat 4 4 × Mat 4 4 :=
  padCLM.prodMap ((2 : ℝ) • padCLM)

def massPart (b : Bass) (y : V 3) : Item :=
  ((2 * b.m / rad y) • 1, 0)

/-- Cauchy data for the proxy wave. -/
def initial (b : Bass) : WaveData :=
  fun y => lift (b.d y - (1,0) - massPart b y)

variable (b : Bass) {y : V 3} {R : ℝ}

lemma mass_cd (hy : y ≠ 0) : ContDiffAt ℝ ∞ (massPart b) y :=
  ((contDiffAt_const.div (contDiffAt_rad hy) (rad_pos_iff.mpr hy).ne').smul
    contDiffAt_const).prodMk contDiffAt_const

def offset (b : Bass) (R : ℝ) : Data :=
  fun y => (1,0) + R⁻¹ • massPart b y

lemma mass_high (hy : y ≠ 0) :
    Tracks ∞ atTop w1 (fun _ => Data.euclidean) (offset b) y := by
  apply ((tendsCAt_const Real.tendsto_sqrt_atTop.inv_tendsto_atTop).smul
    (mass_cd b hy).tendsCAt).congr
  · filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with p hp
    rw [offset, Data.euclidean, add_sub_cancel_left, w1, smul_smul]
    congr 1
    rw [Pi.inv_apply]
    field_simp
    rw [Real.sq_sqrt hp.le]
  · exact Eventually.of_forall fun _ => zero_smul ..

lemma mass_scale (hr : 0 < R) : massPart b (R • y) = R⁻¹ • massPart b y := by
  simp only [massPart, rad_smul, abs_of_pos hr, div_eq_mul_inv, mul_inv,
    Prod.smul_mk, smul_zero, smul_smul]
  rw [mul_left_comm _ R⁻¹]

lemma scaled (hr : 0 < R) :
    zoom (initial b) R y = lift (b.d.zoom R y - offset b R y) := by
  rw [zoom, initial, offset, ← sub_sub, ← mass_scale b hr]
  apply Prod.ext
  · rfl
  · change R • (2 : ℝ) • padCLM (b.d.k _ - 0 - 0) =
      (2 : ℝ) • padCLM (R • b.d.k _ - 0 - 0)
    simp only [sub_zero, map_smul]
    rw [smul_comm]

lemma follows {j : ℕ∞ω} {w : ℝ → ℝ} {d : ℝ → Data} {a : ℝ → WaveData}
    (hy : y ≠ 0)
    (h : Tracks j atTop w d (fun R => b.d.zoom R) y)
    (ha : ∀ R y, y ≠ 0 → a R y = lift (d R y - offset b R y)) :
    Tracks j atTop w a (zoom (initial b)) y := by
  apply (TendsCAt.post h lift.contDiff.contDiffAt).congr
  · filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_snd.eventually (isOpen_ne.mem_nhds hy)] with p hp hy
    rw [scaled b hp, ha _ _ hy, ← map_sub, ← map_smul, sub_sub_sub_cancel_right]
  · exact Eventually.of_forall fun _ => map_zero lift

lemma raw : data b.m b.B y - Data.euclidean y - massPart b y =
    (Plane.L b.B (tx 0 y), (2⁻¹ : ℝ) • pd 0 (Plane.L b.B) (tx 0 y)) := by
  rw [data, Data.euclidean, massPart]
  apply Prod.ext
  · dsimp only [Prod.fst_sub]; module
  · simp

variable [NP.Alt.CircleAPI]

lemma leading (hy : y ≠ 0) :
    lift (baseline b.m b.B R y - offset b R y) =
      R⁻¹ • baseData (sail b.B) y := by
  rw [baseline, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, offset]
  change lift ((Data.euclidean y + _) - (Data.euclidean y + _)) = _
  rw [add_sub_add_left_eq_sub, ← smul_sub, map_smul, raw]
  have hw : tx 0 y ∈ wedge := bottom hy
  rw [baseData, b.tt.sail_wedge hw, b.tt.sail_pd hw]
  congr 1
  apply Prod.ext
  · rfl
  · change (2 : ℝ) • padCLM ((2⁻¹ : ℝ) • pd 0 (Plane.L b.B) (tx 0 y)) = _
    rw [map_smul, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl

lemma data_estimates : DataSpec 900 (b.j + 100) (sail b.B) (initial b) where
  smooth _ hy := lift.contDiff.comp_contDiffAt _ ((b.vac.cd.contDiffAt.sub
    contDiffAt_const).sub (mass_cd b hy))
  high y hy := by
    have hk : ((b.j + 100 : ℕ) : ℕ∞ω) + 1 ≤ ((b.j + 200 : ℕ) : ℕ∞ω) := by
      norm_cast; omega
    have h := (mass_high b hy).of_le (hk.trans (WithTop.coe_le_coe.mpr le_top))
    apply follows b hy (h.symm.trans ((b.high hy).of_le hk))
    intro R y _
    rw [sub_self, map_zero]
    rfl
  low y hy := follows b hy ((b.low hy).of_le (by decide)) (fun _ _ hy => (leading b hy).symm)

/-! ## The Cartesian wave -/

lemma ideal_wave : WaveSpec 900 (sail b.B) (trim b.B) where
  order := WithTop.coe_le_coe.mpr le_top
  cd h p := (b.tt.sail_cd ⟨h,p⟩).of_le (by decide)
  reg h p := (b.tt.trim_cd ⟨h,p⟩).of_le (by decide)
  cut _ p := b.tt.trim_eq p
  degree h := b.tt.sail_homog (wedge_closed h)
  wave _ h := ⟨(b.tt.sail_cd (wedge_closed h)).of_le (by decide), b.tt.wave (wedge_closed h)⟩
  symm := sail_symm _

lemma linear_vac {z} (hz : z ∈ wedge) : Covariance.LinearVac (sail b.B) z where
  cd := (b.tt.sail_cd (wedge_closed hz)).of_le (by decide)
  symm := sail_symm _
  spatial := sail_zero_left _
  ricci := b.tt.ricci (wedge_closed hz)

lemma trace (hy : y ≠ 0) :
    Covariance.trace (sail b.B) y = (data 0 b.B - Data.euclidean) y := by
  have hw : tx 0 y ∈ wedge := bottom hy
  rw [Covariance.trace, b.tt.sail_wedge hw, b.tt.sail_pd hw,
    Pi.sub_apply, data, Data.euclidean]
  have e (A) : sliceMetric (pad A) = A := by ext; rw [sliceMetric_apply, pad_succ]
  simp [e]

lemma ripple [Static.API] [CurvatureAPI] [SecondAPI] :
    Ripple b (resolved (sail b.B) (trim b.B)) (proxy (initial b)) where
  toWaveProfile := (ideal_wave b).profile (data_estimates b)
  van := (ideal_wave b).vanish
  propagate _ _ base fix cd look :=
    (Transmission.Shift.mk (linear_vac b) (base _) (fix _) (cd _) (ideal_wave b).agree (look _)).transmit
      b (fun _ => trace b)

end Input

/-- The linear radiation supply. -/
public theorem power [Static.API] [CurvatureAPI] [SecondAPI] [NP.Alt.CircleAPI] : PowerAPI where
  ripple b := ⟨_, _, Input.ripple b⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Middle.Model.power

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model
