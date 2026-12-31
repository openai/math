module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Modulation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Recording wave fields in core patches

* Pullback by page charts with cutoff. L² bound, `Link`s.
* Wave and elliptic embedding in `Film`.
* Capture of a movie (a time-dependent spatial model) by a film,
  i.e., folding the time coordinate into the spacetime torus.
* `Paid`, `Rolling`, `ModelH`: the setup of a wave movie,
  its signed time derivative and a strain movie. The strain is signed
  derivative minus a finite spatial model multiplier; on the frequencies
  of interest this corresponds to applying modulation on the film side.
* Energy inequalities for the resulting clip (`spool`).
* Interpolation: `Recorded` for an assignment on path coefficients.
  Estimating `fare` by the atomic path norm. Improvement for the upper
  (high-modulation) part given good control of a derivative after a
  small perturbation.

## Wave shards from a reel

For spooled clips (obtained from coefficient paths)
we provide the packet side of the decomposition into shards.
Compare the long parts in the ADS Xflat dispersion argument.

* Use the reel on the packet coefficients of a wave input
  (relevant labels).
* The bass (low-modulation) part decomposes linearly by label.
  As mass we use the square of the T norm on the component
  plus a negligible floor; estimates for components in T imply
  the requisite square summability and pricing of any subsum.
* Thus to issue the clip, the remaining tasks (see `Handles`) are:
  to tag the relevant labels and establish the localization
  properties of a clip coming from a single fiber component;
  and to relate the crowding and tracking tests on the tags
  to the crossing test.
* We also treat the elliptic side and reduce the supply of profiles
  to properties of a labeled reel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra RM Action MeasureTheory
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
open Filter Topology

/-! ## Chart pullback -/

section
variable {E : Type} [NormedAddCommGroup E]

theorem continuous_cube [LocalGeoAPI] {A : Type} [TopologicalSpace A] {n : ℕ}
    {f : A × V n → E} (hf : Continuous f)
    (hs : ∀ a x, 1/4 < ‖x‖ → f (a, x) = 0)
    {g : A → V n} (hg : Continuous g) :
    Continuous fun a => f (a, intoCube (g a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  rcases lt_or_ge ‖intoCube (g a)‖ (1/2) with h | h
  · have hc : ContinuousAt intoCube (g a) :=
      ContinuousAt.congr (f := fun y => y - g a + intoCube (g a))
        ((continuousAt_id.sub continuousAt_const).add continuousAt_const)
        ((eventually_intoCube h).mono fun _ e => e.symm)
    exact hf.continuousAt.comp (continuousAt_id.prodMk (hc.comp hg.continuousAt))
  · have he := ((continuous_norm_intoCube.comp hg).continuousAt (x := a)).eventually
      (lt_mem_nhds ((by norm_num : (1:ℝ)/4 < 1/2).trans_le h))
    exact (continuousAt_const (y := (0 : E))).congr (he.mono fun _ e => (hs _ _ e).symm)

variable [NormedSpace ℝ E]

/-- Chart pullback, using our simple mask (no density). -/
def pagePull (C : Cell) (d : Page) (f : d.M → E) (X : d.Vec) : E :=
  mask (fun Y => f (C.pt d Y)) (intoCube X)

section
variable (C : Cell) (d : Page)

theorem pagePull_lin [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    Lin (pagePull (E := E) C d) where
  map_add _ _ := funext fun _ => smul_add ..
  map_smul c _ := funext fun _ => smul_comm _ c _

variable [LocalGeoAPI]

theorem pagePull_per (f : d.M → E) : TPer (pagePull C d f) :=
  fun X k => by rw [pagePull, intoCube_add]; rfl

theorem continuous_pagePull_aux {A : Type} [TopologicalSpace A]
    {f : A → d.M → E} (hf : Continuous (Function.uncurry f))
    {X : A → d.Vec} (hX : Continuous X) :
    Continuous fun a => pagePull C d (f a) (X a) := by
  apply continuous_cube (f := fun z => meshCap z.2 • f z.1 (C.pt d z.2)) _ _ hX
  · exact (contDiff_meshCap.continuous.comp continuous_snd).smul
      (hf.comp (continuous_fst.prodMk ((d.continuous_pt _).comp continuous_snd)))
  · intro a x hx
    rw [meshCap_eq_zero hx.le, zero_smul]

theorem pagePull_cont {f : d.M → E} (hf : Continuous f) :
    Continuous (pagePull C d f) :=
  continuous_pagePull_aux C d (f := fun _ => f) (hf.comp continuous_snd) continuous_id

theorem pagePull_joint {f : ℝ → d.M → E} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry fun t => pagePull C d (f t)) :=
  continuous_pagePull_aux C d (f := fun z : ℝ × d.Vec => f z.1)
    (hf.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd

open Front.Tcook Metric

private theorem pagePull_bound [Period] [BaseAPI] {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ X : d.Vec, ‖X‖ ≤ 1/4 → |meshCap X| ≤ D * |d.half (C.board d) X|)
    {f : d.M → E} (hf : Continuous f) (hp : d.Per f) (hm : MemLp f 2 d.waves.μ) :
    lpNorm (pagePull C d f) 2 tvol ≤ D * lpNorm f 2 d.waves.μ := by
  let K := closedBall (0 : d.Vec) (1/4)
  have hk : MeasurableSet K := measurableSet_closedBall
  have hk' : ∀ X ∈ K, ‖X‖ ≤ 25/64 := fun _ h =>
    (mem_closedBall_zero_iff.mp h).trans (by norm_num)
  have hi := (lp_sq_int hm).const_mul (D^2)
  apply le_of_sq_le_sq _ (mul_nonneg hD lpNorm_nonneg)
  rw [lp_two_sq (pagePull_cont C d hf).aestronglyMeasurable, mul_pow, lp_two_sq hm.aestronglyMeasurable,
    ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := intoCube ⁻¹' K)]
  swap
  · intro X hx
    have hl := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
    simp [pagePull, mask, meshCap_eq_zero hl.le]
  rw [show (fun X => ‖pagePull C d f X‖^2) =
      fun X => ‖meshCap (intoCube X) • f (d.pt (C.board d) (intoCube X))‖^2 from rfl,
    setIntegral_cube hk (closedBall_subset_ball (by norm_num))
      (fun X => ‖meshCap X • f (d.pt (C.board d) X)‖^2)]
  refine le_trans ?_ (setIntegral_le_integral
    (s := {p | d.valid (C.board d) p ∧ d.focus (C.board d) p ∈ K})
    hi (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [d.integral_pt _ hk hk']
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((d.integrableOn_pt _ hk hk' _).mp hi.integrableOn)
  filter_upwards [ae_restrict_mem hk] with X hx
  rw [Page.Per.wrap _ hp, norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_pow]
  rw [← mul_assoc, mul_comm (_ ^ 2) (D ^ 2)]
  gcongr
  simpa only [mul_pow, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hd X (mem_closedBall_zero_iff.mp hx)) 2

end

section
variable [LocalGeoAPI]

theorem mesh_bound {n : ℕ} (X : Hy (V n)) : meshCap X ≲ 1 := by
  ugrow [((bump_meshCap .base).jet X 0).val]

theorem pagePull_rate [HPeriod] [BaseAPI] (C : Hy Cell) (d : Page)
    {f : Hy (d.M → E)} (hf : Ev (Continuous f)) (hp : Ev (d.Per f))
    (hm : Ev (MemLp f 2 d.waves.μ)) :
    lpNorm (pagePull C d f) 2 tvol ≲ lpNorm f 2 d.waves.μ := by
  have h (X : Hy d.Vec) (hx : Ev (‖X‖ ≤ 1/4)) : meshCap X ≲[.base] d.half (C.board d) X := by
    have hpos : Ev (0 < d.half (C.board d) X) := .of_forall (d.half_pos ..)
    ugrow [mesh_bound X, (d.jet_half_inv (C.board d) .base
      (hx.mono fun e => e.trans (by norm_num)) 0).val, hpos]
  obtain ⟨D, hD, hD₀, hd⟩ := Budget.base.uniform (fun X => ‖X‖ ≤ 1/4)
    meshCap (d.half (C.board d)) h
  have he : Ev (0 ≤ lpNorm (pagePull C d f) 2 tvol ∧
      lpNorm (pagePull C d f) 2 tvol ≤ D * lpNorm f 2 d.waves.μ) := by
    filter_upwards [hD₀, hd, hf, hp, hm] with _ a b c p m
    exact ⟨lpNorm_nonneg, pagePull_bound C d a.le b c p m⟩
  ugrow [he, hD]

variable [Request] [Design] [Scene] {d : Page} {C : Hy Cell} {A : Hy ℝ}
  {x : Hy d.M} {X : Hy d.Vec} {f : Hy (d.M → E)} {r : WithTop ℝ}

omit [Request] [Design] [Scene] in
theorem pagePull_point (C : Hy Cell) (d : Page) (f : Hy (d.M → E)) (X : Hy d.Vec) :
    ‖pagePull C d f X‖ ≲ ‖f (C.pt d (intoCube X))‖ := by
  unfold pagePull mask
  vgrow [mesh_bound (intoCube X)]

theorem Match.of_pt (h : Here d C r (C.pt d (intoCube X)))
    (hx : Ev (‖intoCube X‖ ≤ 25/64)) :
    Match d C r (C.pt d (intoCube X)) X :=
  ⟨h, hx.mono fun e => (d.focus_pt _ e).symm⟩

theorem pagePull_audible
    (hf : ∀ x : Hy d.M, Audible (Here d C r x) (f x))
    (X : Hy d.Vec) :
    Audible (There d C r X) (pagePull C d f X) := by
  by_cases hx : Ev (‖intoCube X‖ ≤ 25/64)
  · exact ((hf _).mono fun h => (Match.of_pt h hx).there).smaller
      (by ugrow [pagePull_point C d f X])
  · apply Audible.zero.congr
    filter_upwards [ev_not.mpr hx] with _ h
    rw [pagePull, mask, meshCap_eq_zero (by linarith), zero_smul]

variable [BaseAPI]

theorem Match.pagePull (h : Match d C r x X) (hc : Arena C) (hp : Ev (d.Per f)) :
    Ev (pagePull C d f X = f x) := by
  filter_upwards [h.cube hc, (h.paired hc).same, hp] with _ hn he p
  rw [Core.pagePull, mask_eq _ (by linarith)]
  exact Page.Per.eq_of_cdist _ p he

theorem link_pagePull (hc : Arena C) (hp : Ev (d.Per f))
    (hf : ∀ x : Hy d.M, Audible (Here d C r x) (f x))
    (hb : ∀ x : Hy d.M, ‖f x‖ ≲[faint] A) :
    Link C (.area C r) A f (pagePull C d f) :=
  .mk' (Stable.area hc _) hf (pagePull_audible hf) fun _ {_ _} m =>
    (Echo.refl (hb _)).congr (.of_forall rfl) (m.pagePull hc hp)

theorem link_pagePull_all (hc : Arena C) (hp : Ev (d.Per f)) (ha : A ≲[coarse] 1)
    (hb : ∀ x : Hy d.M, ‖f x‖ ≲[faint] A) :
    Link C .all A f (pagePull C d f) :=
  .all (fun x => by ugrow [hb x, faint_coarse, ha])
    (fun X => by ugrow [pagePull_point C d f X, hb (C.pt d (intoCube X)), faint_coarse, ha])
    fun m => (Echo.refl (hb _)).congr (.of_forall rfl) (m.pagePull hc hp)

open Front.Tcook in
/-- A localized link gives small difference in L² after pullback. -/
theorem Link.pull_diff {g : Hy (d.Vec → E)}
    (h : Link C (.area C (sight d)) A f g) (hc : Arena C)
    (ha : 1 ≲[coarse] A)
    (hp : Ev (d.Per f)) (hf : Ev (Continuous f)) (hg : Ev (Continuous g)) :
    lpNorm (pagePull C d f - g) 2 tvol ≲[faint] √(C.R ^ d.dim) * dust * A := by
  let err : Hy (d.Vec → ℝ) := fun Y => ‖pagePull C d f Y - g Y‖ ^ 2
  have he : Link C (.area C (sight d)) (dust * A ^ 2) 0 err := by
    apply Link.mk' h.stable (fun _ => .zero)
    · intro X
      have hd := (pagePull_audible h.left X).add (h.right X).neg
      simp only [← sub_eq_add_neg] at hd
      unfold err
      exact hd.smaller (by ugrow [hd.poly])
    · intro _ x X m
      unfold err
      apply Echo.tiny
      · change ‖(0 : ℝ)‖ ≲[faint] _
        ugrow []
      · have he := (h.echo trivial m).congr (m.pagePull hc hp) (.of_forall rfl)
        ugrow [he.error]
  have cs := (hf.and hg).mono fun v => (pagePull_cont C d v.1).sub v.2
  have hm : Ev (AEStronglyMeasurable err tvol) :=
    cs.mono fun v => (v.norm.pow 2).aestronglyMeasurable
  have he' := (he.integral hc (fun _ h => h) (fun _ h => h)
    (by ugrow [dust_scale, ha]) (.of_forall aestronglyMeasurable_zero) hm).echo trivial
  have he'' : Echo (C.R ^ d.dim * (dust * A ^ 2)) 0
      (C.jac d * lpNorm (pagePull C d f - g) 2 tvol ^ 2) := by
    apply he'.congr (.of_forall (integral_zero _ _).symm)
    filter_upwards [cs] with _ v
    rw [lp_two_sq v.aestronglyMeasurable]
    rfl
  have he₀ := he''.error
  simp only [zero_sub, norm_neg] at he₀
  have hnn : Ev (0 ≤ C.R ^ d.dim) := hc.scale.radius.mono fun v => pow_nonneg v.1.le _
  ugrow [he₀, hnn, hc.jac_rate d]

end
end

open Front.Tcook

/-! ## Films from separate pieces -/

abbrev WaveVal := WaveIx → ℂ
abbrev WaveView := V 4 → WaveVal

def asWave (u : WaveView) : Film := fun X => Sum.elim (u X) 0
def asEll (v : Signal) : Film := fun X => Sum.elim 0 (v X)

section
variable {u : WaveView} {v : Signal}

theorem waveFilm_add (u v) : waveFilm (asWave u + asEll v) = u := by
  ext X i : 2
  exact add_zero _

theorem ellFilm_add (u v) : ellFilm (asWave u + asEll v) = v := by
  ext X i : 2
  exact zero_add _

theorem asWave_lin : Lin asWave where
  map_add x y := by
    funext X i
    cases i with
    | inl => rfl
    | inr => exact (zero_add _).symm
  map_smul c x := by
    funext X i
    cases i with
    | inl => rfl
    | inr => exact (mul_zero c).symm

theorem asWave_cont (h : Continuous u) : Continuous (asWave u) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl i => exact continuous_pi_iff.mp h i
  | inr => exact continuous_const

theorem asEll_cont (h : Continuous v) : Continuous (asEll v) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl => exact continuous_const
  | inr i => exact continuous_pi_iff.mp h i

theorem asWave_per (h : TPer u) : TPer (asWave u) :=
  fun X k => by rw [asWave, h]; rfl

theorem asWave_norm (u X) : ‖asWave u X‖ ≤ ‖u X‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (i|i)
  · exact norm_le_pi_norm (u X) i
  · exact (norm_zero.trans_le (norm_nonneg _))

theorem asEll_norm (v X) : ‖asEll v X‖ ≤ ‖v X‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (i|i)
  · exact (norm_zero.trans_le (norm_nonneg _))
  · exact norm_le_pi_norm (v X) i

theorem asWave_lp (h : Continuous u) : lpNorm (asWave u) 2 tvol ≤ lpNorm u 2 tvol :=
  lp_mono (memLp_tvol h _) (asWave_norm u)

theorem asEll_lp (h : Continuous v) : lpNorm (asEll v) 2 tvol ≤ lpNorm v 2 tvol :=
  lp_mono (memLp_tvol h _) (asEll_norm v)

theorem only_asWave (p u) : OnlyWave (tape p (asWave u)) := by
  rintro ⟨j,i|i⟩ h
  · cases h
  by_cases h : (j, Sum.inr i) ∈ notes p
  · rw [tape_on h]
    exact congrFun (map_zero analyze) j
  · exact tape_off h _

theorem only_asEll (p v) : OnlyEll (tape p (asEll v)) := by
  rintro ⟨j,i|i⟩ h
  · by_cases h : (j, Sum.inl i) ∈ notes p
    · rw [tape_on h]
      exact congrFun (map_zero analyze) j
    · exact tape_off h _
  · exact (h rfl).elim

end

/-! ## Capture -/

section
variable [Period]
variable {E : Type} [NormedAddCommGroup E]

/-- A spacetime film from slices on the model torus. -/
def capture (C : Cell) (f : ℝ → V 3 → E) (X : V 4) : E :=
  f (C.stamp (intoCube X 0)) (space X)

structure Movie (C : Cell) (f : ℝ → V 3 → E) : Prop where
  joint : Continuous (Function.uncurry f)
  per (t) : TPer (f t)
  short (t) (ht : 1/4 < |C.tick t|) : f t = 0

namespace Movie
variable {C : Cell} {f : ℝ → V 3 → E} (h : Movie C f)
include h

theorem slice (t) : Continuous (f t) := h.joint.comp (continuous_const.prodMk continuous_id)

theorem capture_per [LocalGeoAPI] : TPer (capture C f) := by
  intro X k
  rw [capture, intoCube_add]
  exact h.per _ _ (space k)

omit [NormedAddCommGroup E] h in
theorem read {T} (ht : |T| < 1/2) (X) :
    capture C f (vecT T X) = f (C.stamp T) X := by
  rw [capture, cube_vecT ht, vecT_zero, space_vecT]

theorem capture_cont [LocalGeoAPI] : Continuous (capture C f) := by
  have hc : Continuous (fun z : V 4 × V 1 => f (C.stamp (z.2 0)) (space z.1)) := by
    apply Continuous.comp h.joint (f := fun z : V 4 × V 1 => (C.stamp (z.2 0), space z.1))
    apply Continuous.prodMk
    · unfold Cell.stamp
      fun_prop
    · exact continuous_pi fun _ => (continuous_apply _).comp continuous_fst
  refine continuous_cube hc ?_ (g := fun X (_ : Fin 1) => X 0)
    (continuous_pi fun _ => continuous_apply _)
  intro X T hT
  have e : 1/4 < |C.tick (C.stamp (T 0))| := by
    rw [Cell.tick_stamp]
    exact hT.trans_le ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      fun i => by rw [Subsingleton.elim i 0, Real.norm_eq_abs])
  rw [h.short _ e]
  rfl

end Movie

omit [Period] in
theorem integral_center [NormedSpace ℝ E]
    {g : V 4 → E} (hc : Continuous g) (hp : TPer g) :
    ∫ X, g X ∂tvol = ∫ T in Set.Ioo (-1/2 : ℝ) (1/2), ∫ X, g (vecT T X) ∂tvol := by
  rw [← hp.integral_comp_add (vecT (-1/2) 0),
    integral_tvol (f := fun X => g (X + vecT (-1/2) 0)) (integrable_tvol (by fun_prop))]
  have e (T : ℝ) (X) : vecT T X + vecT (-1/2) 0 = vecT (T + -1/2) X := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ => simp [vecT_succ]
  simp only [e, clockVol]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right (fun T => ∫ X, g (vecT T X) ∂tvol) (-1/2),
    zero_add, show (1:ℝ) + -1/2 = 1/2 by norm_num,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

theorem integral_capture [NormedSpace ℝ E] (C : Cell)
    {g : V 4 → E} (hc : Continuous g) (hp : TPer g)
    (v : ℝ → E) (he : ∀ T, |T| < 1/2 → ∫ X, g (vecT T X) ∂tvol = v (C.stamp T))
    (hz : ∀ t, 1/4 < |C.tick t| → v t = 0) :
    ∫ X, g X ∂tvol = (8 : ℝ)⁻¹ • ∫ t, v t := by
  rw [integral_center hc hp,
    setIntegral_congr_fun measurableSet_Ioo (g := fun T => v (C.stamp T)) (fun T h => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero ?_,
    C.stamp_measure.integral_comp ?_ v, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  · exact C.stamp_measure.measurable.measurableEmbedding
      (Function.LeftInverse.injective C.tick_stamp)
  · exact fun T h => hz _ (by
      rw [Cell.tick_stamp]
      exact lt_of_not_ge fun e => h ⟨by linarith [(abs_le.mp e).1],
        by linarith [(abs_le.mp e).2]⟩)
  · exact he T (abs_lt.mpr ⟨by linarith [h.1], h.2⟩)

theorem tick_compact {F : Type} [Zero F] (C : Cell) (g : ℝ → F)
    (hz : ∀ t, 1/4 < |C.tick t| → g t = 0) : HasCompactSupport g :=
  .of_support_subset_isCompact
    ((isCompact_Icc (a := -(1/4 : ℝ)) (b := 1/4)).image
      (show Continuous C.stamp by unfold Cell.stamp; fun_prop))
    (fun t ht => ⟨_, abs_le.mp (le_of_not_gt fun e => ht (hz t e)), C.stamp_tick t⟩)

namespace Movie
variable {C : Cell} {f : ℝ → V 3 → E} (h : Movie C f)
include h

theorem lp_cont : Continuous fun t => lpNorm (f t) 2 tvol := by
  simp_rw [lp_two (h.slice _).aestronglyMeasurable]
  apply Continuous.sqrt
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact h.joint.norm.pow 2

theorem lp_mem : MemLp (fun t => lpNorm (f t) 2 tvol) 2 volume :=
  h.lp_cont.memLp_of_hasCompactSupport
    (tick_compact C _ (fun t e => by rw [h.short _ e, lpNorm_zero]))

theorem capture_lp [LocalGeoAPI] :
    lpNorm (capture C f) 2 tvol ≤ lpNorm (fun t => lpNorm (f t) 2 tvol) 2 volume := by
  apply le_of_sq_le_sq _ lpNorm_nonneg
  rw [lp_two_sq h.capture_cont.aestronglyMeasurable,
    lp_two_sq h.lp_cont.aestronglyMeasurable,
    integral_capture (g := fun X => ‖capture C f X‖ ^ 2) C
      (h.capture_cont.norm.pow 2) ?_ (fun t => ‖lpNorm (f t) 2 tvol‖ ^ 2) ?_ ?_]
  · exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  · intro X k
    simp only [h.capture_per X k]
  · intro T ht
    simp_rw [read ht, Real.norm_eq_abs, sq_abs, lp_two_sq (h.slice _).aestronglyMeasurable]
  · intro t ht
    simp [h.short _ ht]

end Movie

end

/-! ## Coefficients -/

section
variable {n : ℕ} {f v : ℝ → V n → ℂ}

theorem continuous_analyze (hf : Continuous (Function.uncurry f)) (j) :
    Continuous fun t => analyze (f t) j := by
  have h t : Integrable (f t) tvol :=
    integrable_tvol (hf.comp (continuous_const.prodMk continuous_id))
  simp_rw [analyze_eq (h _)]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact ((continuous_osc _).comp continuous_snd).mul hf

theorem hasDerivAt_analyze (hf : Continuous (Function.uncurry f))
    (hv : Continuous (Function.uncurry v))
    (hd : ∀ t X, HasDerivAt (fun s => f s X) (v t X) t) (t j) :
    HasDerivAt (fun s => analyze (f s) j) (analyze (v t) j) t := by
  have h s : Integrable (f s) tvol :=
    integrable_tvol (hf.comp (continuous_const.prodMk continuous_id))
  have h' : Integrable (v t) tvol :=
    integrable_tvol (hv.comp (continuous_const.prodMk continuous_id))
  simp_rw [analyze_eq (h _), analyze_eq h']
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t 1).prod (isCompact_Icc (a := 0) (b := 1)))
    |>.exists_bound_of_continuousOn hv.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t one_pos)
    (.of_forall fun s => (integrable_osc_mul (h s) _).1)
    (integrable_osc_mul (h t) _)
    (F' := fun s X => osc (-j) X * v s X)
    (integrable_osc_mul h' _).1
    ((ae_restrict_mem measurableSet_Icc).mono fun X hx s hs => by
      rw [norm_mul, norm_osc, one_mul]
      exact hB (s,X) ⟨hs,hx⟩)
    (integrable_const B)
    (.of_forall fun X s _ => (hd s X).const_mul _)).2

end

section
variable [Period]

def ribbon (C : Cell) (f : ℝ → V 3 → ℂ) (j : Λ 4) (t : ℝ) : ℂ :=
  cis (-freq j 0 * C.tick t) * analyze (f t) (space j)

namespace Movie
variable {C : Cell} {f v : ℝ → V 3 → ℂ} (h : Movie C f)
include h

theorem ribbon_cont (j) : Continuous (ribbon C f j) :=
  (continuous_cis.comp (continuous_const.mul
    (show Continuous C.tick by unfold Cell.tick; fun_prop))).mul
    (continuous_analyze h.joint _)

theorem ribbon_short (j t) (ht : 1/4 < |C.tick t|) : ribbon C f j t = 0 := by
  rw [ribbon, h.short t ht, map_zero, Pi.zero_apply, mul_zero]

theorem ribbon_int (j) : Integrable (ribbon C f j) volume :=
  (h.ribbon_cont j).integrable_of_hasCompactSupport
    (tick_compact C _ (h.ribbon_short j))

variable [LocalGeoAPI]

theorem ribbon_analyze (j) :
    analyze (capture C f) j = (8 : ℝ)⁻¹ • ∫ t, ribbon C f j t := by
  rw [analyze_eq (integrable_tvol h.capture_cont)]
  refine integral_capture C (g := fun X => osc (-j) X * capture C f X)
    ((continuous_osc _).mul h.capture_cont)
    (fun X k => congrArg₂ _ (tper_osc _ X k) (h.capture_per X k)) _ ?_ (h.ribbon_short _)
  intro T ht
  rw [ribbon, Cell.tick_stamp, analyze_eq (integrable_tvol (h.slice _)), ← integral_const_mul]
  apply integral_congr_ae (.of_forall fun X => ?_)
  rw [read ht, osc_vecT, freq_neg, Pi.neg_apply, mul_assoc]
  rfl

/-- Relation of signed time derivative to modulation. See `Paid` below. -/
theorem modulation (hv : Movie C v) (s : Sense) (j)
    (hd : ∀ t, HasDerivAt (fun r => Complex.I * s.val * analyze (f r) (space j))
      (analyze (v t) (space j) + rad (freq (space j)) / 16 * analyze (f t) (space j)) t) :
    analyze (capture C v) j +
      s.val * defect s (freq j) / 8 * analyze (capture C f) j = 0 := by
  rw [h.ribbon_analyze, hv.ribbon_analyze, mul_smul_comm, ← smul_add, ← integral_const_mul,
    ← integral_add (hv.ribbon_int _) ((h.ribbon_int _).const_mul _)]
  refine (smul_eq_zero.mpr (.inr (integral_eq_zero_of_hasDerivAt_of_integrable ?_
    ((hv.ribbon_int _).add ((h.ribbon_int _).const_mul _))
    ((h.ribbon_int j).const_mul (Complex.I * s.val)))))
  intro t
  have ht : HasDerivAt C.tick (1/8) t :=
    (((hasDerivAt_id' t).sub_const _).div_const _).add_const _
  have hc := (hasDerivAt_cis _).scomp t (ht.const_mul (-freq j 0))
  have hs : (s.val : ℂ) ^ 2 = 1 := by
    have : s.val ^ 2 = 1 := by rw [← sq_abs, s.abs_val, one_pow]
    exact_mod_cast this
  convert hc.mul (hd t) using 1
  · funext r; dsimp [ribbon]; ring
  · dsimp only [ribbon, defect, Function.comp_apply]
    rw [freq_space, Complex.real_smul]
    push_cast
    linear_combination
      (s.val:ℂ) * (freq j 0) / 8 * cis (-freq j 0 * C.tick t) * analyze (f t) (space j) *
        Complex.I_sq +
      (rad (freq (space j)):ℂ) / 16 * cis (-freq j 0 * C.tick t) *
        analyze (f t) (space j) * hs

/-- Witness to a non-small coefficient, using the short time support. -/
theorem sample (j) :
    ∃ t, ‖analyze (capture C f) j‖ ≤ ‖analyze (f t) (space j)‖ := by
  let a := C.stamp (-1/4)
  let b := C.stamp (1/4)
  have he : b - a = 4 := by unfold a b Cell.stamp; ring
  have hab : a ≤ b := by linarith
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (h.ribbon_cont j).norm.continuousOn
  refine ⟨t, ?_⟩
  rw [h.ribbon_analyze, norm_smul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b) ?_]
  swap
  · exact fun t' he' => h.ribbon_short _ _ (lt_of_not_ge fun e => he' (by
      dsimp [a,b,Cell.stamp]
      obtain ⟨_,_⟩ := abs_le.mp e
      unfold Cell.tick at *
      constructor <;> linarith))
  have hu := norm_setIntegral_le_of_norm_le_const
    (measure_Icc_lt_top (μ := volume))
    (fun s hs => show ‖ribbon C f j s‖ ≤ ‖ribbon C f j t‖ from ht hs)
  rw [ribbon, norm_mul, norm_cis, one_mul, Real.volume_real_Icc_of_le hab, he] at hu
  rw [Real.norm_of_nonneg (by norm_num)]
  linarith [norm_nonneg (analyze (f t) (space j))]

end Movie
end

/-! ## Graph inequality -/

abbrev Frames := ℝ → V 3 → WaveVal

/-- Cost in L² over time and space. -/
def length (f : Frames) : ℝ := lpNorm (fun t => lpNorm (f t) 2 tvol) 2 volume

section
variable [Period]

/-- From a time-dependent field to a clip. -/
def spool (C : Cell) (p : ℝ) (f : Frames) : Clip :=
  tape p (asWave (capture C f))

theorem spool_lin (C p) : Lin (spool C p) :=
  (tape_lin p).comp (asWave_lin.comp (show Lin (capture C : Frames → WaveView) from
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩))

theorem only_spool (C p f) : OnlyWave (spool C p f) := only_asWave _ _

theorem cut_spool (C p f) : CutClip p (spool C p f) := cut_tape _ _

variable {C : Cell} {p : ℝ} {f : Frames}

theorem spool_note {j i} (hn : (j, Sum.inl i) ∈ notes p) :
    spool C p f (j, .inl i) = analyze (capture C (fun t X => f t X i)) j :=
  tape_on hn _

theorem Movie.component (h : Movie C f) (i) : Movie C (fun t X => f t X i) where
  joint := continuous_pi_iff.mp h.joint i
  per t X k := congrFun (h.per t X k) i
  short t ht := by rw [h.short t ht]; rfl

theorem Movie.bulk [LocalGeoAPI] (h : Movie C f) (p) :
    bulk p (spool C p f) ≤ √(Fintype.card LeafIx) * length f :=
  (bulk_tape p (memLp_tvol (asWave_cont h.capture_cont) 2)).trans
    (mul_le_mul_of_nonneg_left ((asWave_lp h.capture_cont).trans h.capture_lp)
      (Real.sqrt_nonneg _))

/-- A strain movie records signed derivative minus model Hamiltonian. -/
structure Paid (C : Cell) (p : ℝ) (f g : Frames) : Prop where
  field : Movie C f
  strain : Movie C g
  equation (t k i) (hk : rad (freq k) ∈ Set.Icc p (256*p)) :
    HasDerivAt (fun r => Complex.I * i.1.val * listenCf (f r) k i)
      (listenCf (g t) k i + rad (freq k) / 16 * listenCf (f t) k i) t

namespace Paid
variable [LocalGeoAPI] {g : Frames} (h : Paid C p f g)
include h

theorem coefficient (R) {n} (hn : n ∈ notes p) :
    massWeight R n * ‖spool C p f n‖ =
      R⁻¹ * ‖spool C p f n‖ + 8 * ‖spool C p g n‖ := by
  obtain ⟨j,i|i⟩ := n
  swap
  · rw [only_spool _ _ f _ rfl, only_spool _ _ g _ rfl]
    simp
  have hk : rad (freq (space j)) ∈ Set.Icc p (256*p) := by
    rw [← freq_space]
    exact ⟨(mem_notes.mp hn).2 rfl,
      (space_rad_le _).trans (modes_rad_bound (mem_notes.mp hn).1)⟩
  have hm := (h.field.component i).modulation (h.strain.component i) i.1 j
    (fun t => h.equation t _ i hk)
  change (R⁻¹ + |defect i.1 (freq j)|) * _ = _
  rw [spool_note hn, spool_note hn, eq_neg_of_add_eq_zero_left hm, norm_neg,
    norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, i.1.abs_val, Complex.norm_ofNat]
  ring

theorem meter {R} (hR : 0 ≤ R) :
    meter R p (spool C p f) ≤
      √(Fintype.card LeafIx) * (R⁻¹ * length f + 8 * length g) := calc
  _ = rss (notes p) (fun n => R⁻¹ * ‖spool C p f n‖ + 8 * ‖spool C p g n‖) :=
    rss_congr (fun _ hn => h.coefficient R hn)
  _ ≤ R⁻¹ * bulk p (spool C p f) + 8 * bulk p (spool C p g) := by
    rw [bulk, bulk, ← rss_mul (inv_nonneg.mpr hR), ← rss_mul (by norm_num : (0:ℝ) ≤ 8)]
    exact rss_add_le ..
  _ ≤ _ := by
    rw [mul_add, mul_left_comm _ R⁻¹, mul_left_comm _ 8]
    gcongr
    · exact h.field.bulk _
    · exact h.strain.bulk _

end Paid
end

/-! ## Model Hamiltonian via a finite dial -/

section
variable {I J : Type} {n : ℕ}

theorem listenCf_lin (j : Λ n) :
    Lin (fun f : V n → I → ℂ => listenCf f j) where
  map_add x y := funext fun i => congrFun (map_add analyze (x · i) (y · i)) j
  map_smul c x := funext fun i => congrFun (map_smul analyze c (x · i)) j

theorem continuous_listenCf {f : ℝ → V n → I → ℂ}
    (hf : Continuous (Function.uncurry f)) (j) :
    Continuous fun t => listenCf (f t) j :=
  continuous_pi fun i => continuous_analyze
    (f := fun t X => f t X i) (continuous_pi_iff.mp hf i) j

variable [Fintype I] (M : Dial n I J)

theorem Dial.lin : Lin M.play where
  map_add x y := by
    funext X
    have he j : listenCf (x+y) j = _ := (listenCf_lin j).map_add x y
    simp only [Pi.add_apply, Dial.play, series, he, Matrix.mulVec_add, smul_add,
      Finset.sum_add_distrib]
  map_smul c x := by
    funext X
    have he j : listenCf (c • x) j = _ := (listenCf_lin j).map_smul c x
    simp only [Pi.smul_apply, Dial.play, series, he, Matrix.mulVec_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem Dial.joint {f : ℝ → V n → I → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry fun t => M.play (f t)) :=
  continuous_finsetSum _ fun k _ => ((continuous_osc k).comp continuous_snd).smul
    (continuous_const.matrix_mulVec ((continuous_listenCf hf k).comp continuous_fst))

end

abbrev SliceDial := Dial 3 WaveIx WaveIx

structure ModelH (p : ℝ) (M : SliceDial) : Prop where
  finite : M.Finite
  annulus (k) (hk : rad (freq k) ∈ Set.Icc p (256*p)) :
    M.value k = (rad (freq k) / 16) • (1 : Matrix _ _ ℂ)

def strain (M : SliceDial) (f v : Frames) : Frames :=
  fun t => v t - M.play (f t)

section
variable [Period] {C : Cell} {f v : Frames}

/-- Signed time derivative. -/
structure Rolling (C : Cell) (f v : Frames) : Prop where
  field : Movie C f
  speed : Movie C v
  deriv (t X i) : HasDerivAt (fun r => Complex.I * i.1.val * f r X i) (v t X i) t

namespace Rolling
variable (h : Rolling C f v)
include h

theorem listen_deriv (t k i) :
    HasDerivAt (fun r => Complex.I * i.1.val * listenCf (f r) k i)
      (listenCf (v t) k i) t := by
  let c := Complex.I * i.1.val
  have hd := hasDerivAt_analyze (f := fun r => c • fun X => f r X i)
    (continuous_const.mul (h.field.component i).joint)
    (h.speed.component i).joint (fun t X => h.deriv t X i) t k
  simp_rw [map_smul] at hd
  exact hd

theorem strain_movie (M : SliceDial) : Movie C (strain M f v) where
  joint := h.speed.joint.sub (M.joint h.field.joint)
  per t X k := congrArg₂ (· - ·) (h.speed.per t X k) (M.per (f t) X k)
  short t ht := by
    rw [strain, h.speed.short t ht, h.field.short t ht, M.lin.map_zero, sub_zero]

theorem paid {p M} (hm : ModelH p M) : Paid C p f (strain M f v) where
  field := h.field
  strain := h.strain_movie M
  equation t k i hk := by
    have he : listenCf (strain M f v t) k = _ :=
      (listenCf_lin k).map_sub (v t) (M.play (f t))
    rw [he, M.play_cf hm.finite, hm.annulus k hk, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_ofNat, sub_add_cancel]
    exact h.listen_deriv t k i

end Rolling
end

/-! ## Perturbing diagonal dials -/

section
variable {n : ℕ} {I : Type} [Fintype I]

theorem Dial.sub_bound {M N : Dial n I I} (hm : M.Finite) (hn : N.Finite)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ k v i, ‖((M.value k - N.value k) *ᵥ v) i‖ ≤ D * ‖v i‖)
    {f : V n → I → ℂ} (hf : MemLp f 2 tvol) :
    lpNorm (M.play f - N.play f) 2 tvol ≤ D * (√(Fintype.card I) * lpNorm f 2 tvol) := by
  classical
  let s := (M.set ∪ N.set) ×ˢ (Finset.univ : Finset I)
  have he k : listenCf (M.play f - N.play f) k = (M.value k - N.value k) *ᵥ listenCf f k := by
    rw [Matrix.sub_mulVec, ← M.play_cf hm, ← N.play_cf hn]
    exact (listenCf_lin k).map_sub (M.play f) (N.play f)
  apply le_trans (le_rss_listen (s := s)
    (memLp_tvol ((M.continuous f).sub (N.continuous f)) 2) ?_)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (rss_listen_le hf s) hd)
    rw [← rss_mul hd]
    apply rss_mono (fun _ _ => norm_nonneg _)
    rintro ⟨k,i⟩ -
    rw [he]
    exact h ..
  · intro k i hi
    simp only [s, Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true,
      not_or] at hi
    rw [he, hm k hi.1, hn k hi.2, sub_zero, Matrix.zero_mulVec]
    rfl

theorem Dial.sub_rate [Nonempty I]
    {M N : Hy (Dial n I I)} (hm : Ev M.Finite) (hn : Ev N.Finite)
    {D : Hy ℝ} {b : Budget}
    (h : ∀ (k : Hy (Λ n)) (v : Hy (I → ℂ)) (i : Hy I),
      ‖((M.value k - N.value k) *ᵥ v) i‖ ≲[b] D * ‖v i‖)
    {f : Hy (V n → I → ℂ)} (hf : Ev (MemLp f 2 tvol)) :
    lpNorm (M.play f - N.play f) 2 tvol ≲[b] D * lpNorm f 2 tvol := by
  obtain ⟨K, hK, hK₀, he⟩ := b.uniform (fun _ : Λ n × (I → ℂ) × I => True)
    (fun z => ‖((M.value z.1 - N.value z.1) *ᵥ z.2.1) z.2.2‖)
    (fun z => D * ‖z.2.1 z.2.2‖)
    (fun z _ => h z.1 z.2.1 z.2.2)
  have hb : Ev (|lpNorm (M.play f - N.play f) 2 tvol| ≤
      K * |D| * (√(Fintype.card I) * lpNorm f 2 tvol)) := by
    filter_upwards [hm, hn, hK₀, he, hf] with _ m₁ m₂ p e mem
    rw [abs_of_nonneg lpNorm_nonneg]
    exact sub_bound m₁ m₂ (by positivity)
      (fun k v i => by simpa only [abs_mul, abs_norm, mul_assoc] using e (k,v,i) trivial) mem
  ugrow [hb, hK]

end

/-! ## Interpolation

Suppose we have a linear reel producing movies from coefficient paths
(on a rake), and a corresponding strain movie paying for modulation.
The slice costs are controlled by coefficient norms, including one
derivative for strain. Then the clip made by spooling the movie
has fare controlled by the path norm T. This follows atomically.
Moreover its high modulation part is particularly cheap if we
can almost pay for a derivative.
-/

open Front

abbrev Strand (r : Rake) := ℝ → r.Fiber

abbrev BandReel (r : Rake) := Strand r → Frames

abbrev Thread (r : Hy Rake) := [UIdx] → Strand r
abbrev Reel (r : Hy Rake) := [UIdx] → BandReel r

variable [Request] [Design] [Scene]

structure Recorded (C : Hy Cell) (p : Hy ℝ) (r : Hy Rake) (u : Reel r) : Prop where
  scale : BasicScale C
  linear : Ev (Lin u)
  pays (a : Thread r) (ha : Ev (Tpath a)) :
    ∃ g : Hy Frames, Ev (Paid C p (u a) g) ∧
      ∀ t : Hy ℝ,
        (lpNorm (u a t) 2 tvol ≲[faint] ‖a t‖) ∧
        (lpNorm (g t) 2 tvol ≲[faint] C.R⁻¹ * ‖a t‖ + ‖deriv a t‖)

variable {C : Hy Cell} {p : Hy ℝ} {r : Hy Rake} {u : Reel r} {a v : Thread r}

theorem BasicScale.mass (hc : BasicScale C) : Ev (pathMass C.R = C.R⁻¹) :=
  hc.radius.mono fun e => pathMass_of_small e.1 e.2

theorem length_slice_bound {f : Hy Frames} (ha : Ev (Tpath a))
    (h : ∀ t : Hy ℝ, lpNorm (f t) 2 tvol ≲[faint] ‖a t‖) :
    length f ≲[faint] lpNorm a 2 volume := by
  obtain ⟨K, hK, hK₀, he⟩ := faint.uniform (fun _ => True)
    (fun t => lpNorm (f t) 2 tvol) (fun t => ‖a t‖) (fun t _ => h t)
  unfold length
  apply faint.of_at hK
  filter_upwards [hK₀, he, ha] with _ p e q
  rw [abs_of_nonneg lpNorm_nonneg, abs_of_nonneg lpNorm_nonneg]
  exact lp_mono_mul p.le q.memLp fun t => by
    simpa only [abs_norm, Real.norm_eq_abs] using e t trivial

theorem length_deriv_bound {f : Hy Frames} (hc : BasicScale C) (ha : Ev (Tpath a))
    (h : ∀ t : Hy ℝ, lpNorm (f t) 2 tvol ≲[faint] C.R⁻¹ * ‖a t‖ + ‖deriv a t‖) :
    length f ≲[faint] Tgraph C.R a := by
  obtain ⟨K, hK, hK₀, he⟩ := faint.uniform (fun _ => True)
    (fun t => lpNorm (f t) 2 tvol) (fun t => C.R⁻¹ * ‖a t‖ + ‖deriv a t‖) (fun t _ => h t)
  unfold length
  apply faint.of_at hK
  filter_upwards [hK₀, he, ha, hc.mass, hc.radius] with _ p e q m rc
  rw [abs_of_nonneg lpNorm_nonneg, abs_of_nonneg (Tgraph_nonneg ..),
    Tgraph, m, mul_add, ← mul_assoc]
  have := rc.1
  apply lp_mono_mul₂ (by positivity) p.le q.memLp q.memLp_deriv
  intro t
  have ht := e t trivial
  rw [abs_of_nonneg (by positivity : 0 ≤ C.R⁻¹ * ‖a t‖ + ‖deriv a t‖),
    mul_add, ← mul_assoc] at ht
  exact ht

namespace Recorded
variable (h : Recorded C p r u)
include h

theorem movie (ha : Ev (Tpath a)) : Ev (Movie C (u a)) := by
  obtain ⟨_, hg, -⟩ := h.pays a ha
  exact hg.mono fun e => e.field

theorem lp (ha : Ev (Tpath a)) :
    length (u a) ≲[faint] lpNorm a 2 volume := by
  obtain ⟨_, -, hg⟩ := h.pays a ha
  exact length_slice_bound ha fun t => (hg t).1

variable [LocalGeoAPI]

theorem bulk (ha : Ev (Tpath a)) :
    bulk p (spool C p (u a)) ≲[faint] lpNorm a 2 volume := by
  have he := (h.movie ha).mono fun e =>
    And.intro (bulk_nonneg p (spool C p (u a))) (e.bulk p)
  ugrow [he, h.lp ha]

theorem meter (ha : Ev (Tpath a)) :
    meter C.R p (spool C p (u a)) ≲[faint] Tgraph C.R a := by
  obtain ⟨g, hg, hb⟩ := h.pays a ha
  have he := (hg.and h.scale.radius).mono fun e =>
    And.intro (meter_nonneg C.R p (spool C p (u a))) (e.1.meter e.2.1.le)
  have hm : Ev (0 ≤ pathMass C.R * lpNorm a 2 volume ∧
      pathMass C.R * lpNorm a 2 volume ≤ Tgraph C.R a) :=
    .of_forall ⟨mul_nonneg (pathMass_nonneg _) lpNorm_nonneg, mass_lpNorm_le_Tgraph ..⟩
  ugrow [he, hm, h.scale.mass, length_deriv_bound h.scale ha (fun t => (hb t).2), h.lp ha]

theorem atom (ha : Ev (Tpath a)) :
    fare C.R p (spool C p (u a)) ≲[faint] Tatom C.R a := by
  have he := h.scale.radius.mono fun e => fare_interp e.1.le p (spool C p (u a))
  have hp : Ev (0 ≤ lpNorm a 2 volume ∧ 0 ≤ Tgraph C.R a) :=
    .of_forall ⟨lpNorm_nonneg, Tgraph_nonneg ..⟩
  unfold Tatom
  ugrow [he, hp, h.bulk ha, h.meter ha]

theorem fare_bound (ha : Ev (Tpath a)) :
    fare C.R p (spool C p (u a)) ≲[faint] T C.R a := by
  simpa only [one_mul] using T_elim_budget (E := r.Fiber) (b := faint) C.R
    (fun z => fare C.R p (spool C p (u z))) (A := 1)
    (.of_forall (fare_nonneg ..))
    ((h.linear.and h.scale.radius).mono fun e x y _ _ => by
      rw [e.1.map_add, (spool_lin ..).map_add]
      exact fare_add_le e.2.1.le ..)
    (fun _ hz => by simpa only [one_mul] using h.atom hz)
    ha

theorem bass_bound (ha : Ev (Tpath a)) :
    fare C.R p (bass p (spool C p (u a))) ≲[faint] T C.R a := by
  ugrow [bass_fare h.scale p (spool C p (u a)), h.fare_bound ha]

theorem upper_bound (ha : Ev (Tpath a)) :
    fare C.R p (upper p (spool C p (u a))) ≲[faint] T C.R a := by
  have he := h.scale.radius.mono fun e =>
    And.intro (fare_nonneg C.R p (upper p (spool C p (u a))))
      (fare_upper e.1.le p (spool C p (u a)))
  ugrow [he, h.fare_bound ha]

theorem upper_save (hp : High C p) (ha : Ev (Tpath a))
    (ht : T C.R a ≲[faint] 1)
    (hd : √(C.R) * lpNorm (deriv a) 2 volume ≲[faint] (p * C.R) ^ (0.1 : ℝ)) :
    fare C.R p (upper p (spool C p (u a))) ≲[faint] pitch := by
  have hl := ha.mono fun e =>
    And.intro (mul_nonneg (Real.sqrt_nonneg (pathMass C.R))
      (show 0 ≤ lpNorm a 2 volume from lpNorm_nonneg)) (sqrtMass_lpNorm_le_T C.R e)
  have he := h.scale.radius.mono fun e =>
    And.intro (fare_nonneg C.R p (upper p (spool C p (u a))))
      (fare_upper_meter e.1.le (only_spool C p (u a)) p)
  have hm := h.meter ha
  unfold Tgraph at hm
  have heq : Ev (threshold p = p * pitch ^ 2) := .of_forall rfl
  ugrow [hp.fast, hp.pitch_sep, h.scale.radius, pitch_scale, h.scale.mass, ht, hd, hl, he, hm,
    heq]

/-- Savings from a driver as in the dispersion hypothesis. -/
theorem upper_discount (hp : High C p) (ha : Ev (Tpath a)) (ht : T C.R a ≲[faint] 1)
    (hv : Ev (Tpath v)) (hd : T C.R (a - v) ≲[faint] voucher cross₁)
    (hw : √(C.R) * lpNorm (deriv v) 2 volume ≲[faint] (p * C.R) ^ (0.1 : ℝ)) :
    fare C.R p (upper p (spool C p (u a))) ≲[faint] voucher cross₁ := by
  have hs := voucher_scale (Or.inl rfl)
  have he := (ha.and hv).mono fun e => e.1.sub e.2
  have hb : T C.R v ≲[faint] 1 := by
    have hi : Ev (0 ≤ T C.R v ∧ T C.R v ≤ T C.R a + T C.R (a - v)) := by
      filter_upwards [ha, he] with _ x y
      exact ⟨T_nonneg .., by simpa only [sub_sub_cancel] using T_sub_le C.R x y⟩
    ugrow [hs, hi, ht, hd]
  let F : [UIdx] → Strand r → ℝ := fun z => fare C.R p (upper p (spool C p (u z)))
  have hF : Ev (0 ≤ F a ∧ F a ≤ F (a - v) + F v) := by
    filter_upwards [h.linear, h.scale.radius] with _ l rc
    refine ⟨fare_nonneg .., ?_⟩
    nth_rw 1 [← sub_add_cancel a v]
    unfold F
    rw [l.map_add, (spool_lin ..).map_add, map_add]
    exact fare_add_le rc.1.le ..
  unfold F at hF
  ugrow [hF, h.upper_bound he, h.upper_save hp hv hb hw, hs, hd]

end Recorded

end

/-! ## Scales for input profiles -/

open Years Front

section
variable [Request] [Design] [Scene]

theorem High.rakeScale {C : Hy Cell} {p : Hy ℝ} (hp : High C p) (hc : BasicScale C) :
    RakeScale p C.R :=
  ⟨hp.pos, hc.radius.mono (·.1), hc.radius.mono (·.2), by ugrow [hp.fast],
    by ugrow [hp.poly hc]⟩

open scoped Years.TimePrice RM.BudgetPrice SessionPrice

theorem High.driver_freq {C : Hy Cell} {p : Hy ℝ} (hp : High C p)
    (hc : BasicScale C) :
    Ev (N ^ (dFlat / 2) ≤ p * C.R) := by
  price [hp.low, hp.one_le, hc.radius]

theorem High.soft_freq {C : Hy Cell} {p : Hy ℝ} (hp : High C p)
    (hc : BasicScale C) :
    N ^ (2 * zed) ≲[faint] p ^ (0.5 : ℝ) := by
  price [hp.fast, hc.fast, hc.lo]

theorem Valid.session [Pace] [Span] {C : Hy Cell} {p : Hy ℝ} {i : HPane}
    (h : Valid i C) (hp : High C p) :
    Session i C.scale p where
  toVisit := h.visit
  base := h.base
  p_low := by
    have hr : Ev (0 < C.R ∧ C.R ≤ 1) := h.visit.radius
    change Ev (_ ≤ p * C.R)
    price [hr, hp.low, hp.one_le]
  p_high := by ugrow [hp.high, h.gear]

end

/-! ## Paths of packet coefficients -/

namespace Cell
variable [RakePt]

abbrev rake (C : Cell) (p : ℝ) := C.scale.frame p

abbrev PlayerId (C : Cell) (p : ℝ) := (C.rake p).Label

def players (C : Cell) (p : ℝ) : Finset (C.PlayerId p) := by
  classical
  exact (C.scale.relevant (C.rake p)).toFinset

theorem mem_players {C : Cell} {p l} :
    l ∈ C.players p ↔ l ∈ C.scale.relevant (C.rake p) := by
  classical
  exact Set.mem_toFinset

variable [Period]

/-- Packet path restricted to a subset of the labels. -/
def part (C : Cell) (p : ℝ) (x : RunField) (J : Finset (C.PlayerId p)) : Strand (C.rake p) :=
  C.scale.packet (C.rake p) (wavePart x) J

/-- Relevant part. -/
def chorus (C : Cell) (p : ℝ) (x : RunField) : Strand (C.rake p) :=
  C.part p x (C.players p)

variable (C : Cell) (p : ℝ) (x : RunField)

theorem chorus_eq :
    C.chorus p x = C.scale.packet (C.rake p) (wavePart x)
      (C.scale.relevant (C.rake p)) := by
  classical
  rw [chorus, part, players, Set.coe_toFinset]

theorem part_on {J l} (hl : l ∈ J) (t) :
    C.part p x J t l = C.scale.cutoff t • (C.rake p).coeff (wavePart x) t l := by
  unfold part LocalScale.packet
  change C.scale.cutoff t • ((J : Set _).indicator _ l : ℂ) = _
  rw [Set.indicator_of_mem (Finset.mem_coe.mpr hl)]

theorem part_off {J l} (hl : l ∉ J) (t) :
    C.part p x J t l = 0 := by
  unfold part LocalScale.packet
  change C.scale.cutoff t • ((J : Set _).indicator _ l : ℂ) = _
  rw [Set.indicator_of_notMem (mt Finset.mem_coe.mp hl), smul_zero]

theorem part_sum (J) : ∑ l ∈ J, C.part p x {l} = C.part p x J := by
  classical
  ext t l : 2
  rw [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases h : l ∈ J
  · rw [Finset.sum_eq_single_of_mem l h,
      part_on _ _ _ (Finset.mem_singleton_self l), part_on _ _ _ h]
    exact fun _ _ ne => part_off _ _ _ (mt Finset.mem_singleton.mp (Ne.symm ne)) _
  · rw [part_off _ _ _ h]
    apply Finset.sum_eq_zero
    intro k hk
    exact part_off _ _ _ (mt Finset.mem_singleton.mp (show l ≠ k from
      fun e => h (e ▸ hk))) _

theorem part_empty : C.part p x ∅ = 0 := by rw [← part_sum, Finset.sum_empty]

/-- T cost of a component. -/
def voice (l : C.PlayerId p) : ℝ :=
  T C.R (fun t => C.part p x {l} t l)

theorem voices (J) : (∑ l, T C.R (fun t => C.part p x J t l) ^ 2) =
    ∑ l ∈ J, C.voice p x l ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ J)]
  · apply Finset.sum_congr rfl
    intro l h
    have e : (fun t => C.part p x J t l) = fun t => C.part p x {l} t l := by
      funext t
      rw [part_on _ _ _ h, part_on _ _ _ (Finset.mem_singleton_self l)]
    rw [voice, e]
  · intro l _ h
    have e : (fun t => C.part p x J t l) = 0 := funext (part_off _ _ _ h)
    rw [e, T_zero, zero_pow (by decide : 2 ≠ 0)]

end Cell

/-! ## Negligible floor -/

variable [Request] [Design]

section

def depth [Moment] : ℕ := ⌈stretch ^ 2⌉₊

/-- Negligible floor for masses. -/
def floorFee [Moment] : ℝ := √((2 ^ depth : ℝ)⁻¹)

variable [Scene]

theorem depth_small : ↑depth ≲[faint] 1 := by
  have he : Ev (0 ≤ (depth : ℝ) ∧ (depth : ℝ) ≤ stretch ^ 2 + 1) :=
    .of_forall ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (sq_nonneg _)).le⟩
  ugrow [he, stretch_scale]

open scoped Years.TimePrice RM.BudgetPrice SessionPrice in
theorem floor_small : Ev (0 < floorFee) ∧ (floorFee ≺[coarse] 1) := by
  refine ⟨.of_forall (by intro; unfold floorFee; positivity), ?_⟩
  suffices (2 ^ depth : ℝ)⁻¹ ≺[coarse] 1 by unfold floorFee; ugrow [this]
  apply power_decay (A := m⁻¹) (B := 1) (by price []) (by ugrow [])
  intro k
  have hk : Ev ((k : ℝ) ≤ stretch * Real.log 2) := by
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    ugrow [stretch_scale, hp]
  have he : Ev (0 < m⁻¹ ^ k ∧ m⁻¹ ^ k ≤ (2 ^ depth : ℝ)) := by
    filter_upwards [hk, stretch_scale.1] with _ b pos
    have hp := pow_pos (inv_pos.mpr m_pos) k
    refine ⟨hp, (Real.log_le_log_iff hp (by positivity)).mp ?_⟩
    rw [Real.log_pow, Real.log_pow]
    exact (mul_le_mul_of_nonneg_right b pos.le).trans
      (calc
        _ = stretch ^ 2 * Real.log 2 := by dsimp [stretch]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_pos (by norm_num)).le)
  ugrow [he]
end

/-! ## Shards -/

section
variable [Moment] [Period] [RakePt]

def dues (C : Cell) (p : ℝ) (x : RunField) (l : C.PlayerId p) : ℝ :=
  C.voice p x l ^ 2 + floorFee

def duesOn (C : Cell) (p : ℝ) (x : RunField) (J : Finset (C.PlayerId p)) : ℝ :=
  ∑ l ∈ J, dues C p x l

variable (C : Cell) (p : ℝ) (x : RunField)

theorem dues_nonneg (l) : 0 ≤ dues C p x l := by unfold dues floorFee; positivity

theorem duesOn_nonneg (J) : 0 ≤ duesOn C p x J :=
  Finset.sum_nonneg fun _ _ => dues_nonneg ..

theorem duesOn_mono {J K} (h : J ⊆ K) : duesOn C p x J ≤ duesOn C p x K :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => dues_nonneg ..)

theorem dues_eq (J) :
    duesOn C p x J = (∑ l, T C.R (fun t => C.part p x J t l) ^ 2) + J.card * floorFee := by
  unfold duesOn dues
  rw [Finset.sum_add_distrib, C.voices, Finset.sum_const, nsmul_eq_mul]

theorem dues_bound {J} (h : Tpath (C.part p x J)) :
    duesOn C p x J ≤ T C.R (C.part p x J) ^ 2 + J.card * floorFee := by
  rw [dues_eq]
  gcongr
  exact (Real.sqrt_le_iff.mp (T_components C.R h)).2

theorem dues_floor {J} (hne : J.Nonempty) : floorFee ≤ duesOn C p x J := by
  obtain ⟨l, hl⟩ := hne
  exact (show floorFee ≤ dues C p x l from le_add_of_nonneg_left (sq_nonneg _)).trans
    (Finset.single_le_sum (f := dues C p x) (fun _ _ => dues_nonneg ..) hl)

theorem dues_price {J} (h : Tpath (C.part p x J)) :
    T C.R (C.part p x J) ≤ √3 * ((1 + depth) * (√2 * √(duesOn C p x J)) +
      floorFee * lpNorm (deriv (C.part p x J)) 2 volume) := by
  apply (T_of_components C.R h depth).trans
  have := lpNorm_nonneg (f := deriv (C.part p x J)) (p := 2) (μ := volume)
  rw [dues_eq, floorFee, ← one_div (2 ^ depth : ℝ)]
  gcongr
  · exact le_add_of_nonneg_right (by positivity)
  · exact inv_le_one_of_one_le₀ (one_le_pathMass C.R)

def packBass [Inhabited (C.PlayerId p)] (u : BandReel (C.rake p)) (tag : C.PlayerId p → Tag) :
    Shards where
  ι := C.PlayerId p
  inh := inferInstance
  ids := C.players p
  tag := tag
  mass := dues C p x
  clip l := bass p (spool C p (u (C.part p x {l})))

theorem batch_bass [Inhabited (C.PlayerId p)] {u : BandReel (C.rake p)} (hu : Lin u) (tag)
    (J : Finset (C.PlayerId p)) :
    (packBass C p x u tag).batch J = bass p (spool C p (u (C.part p x J))) := by
  rw [← C.part_sum, Lin.map_sum hu, Lin.map_sum (spool_lin ..), map_sum]
  rfl

end

variable [Scene] [RakeData]

-- Label nonemptiness, useful for lifting through the ultrafilter.

abbrev Cell.inh [RakePositive] [UIdx] (C : Cell) (p : ℝ) : Inhabited (C.PlayerId p) :=
  ⟨⟨⟨0, RakePositive.pos p C.R C.c.1⟩, .pos, 0, 0⟩⟩

abbrev Handle (C : Hy Cell) (p : Hy ℝ) := [UIdx] → C.PlayerId p
abbrev SectionIds (C : Hy Cell) (p : Hy ℝ) := [UIdx] → Finset (C.PlayerId p)
abbrev Names (C : Hy Cell) (p : Hy ℝ) := [UIdx] → C.PlayerId p → Tag
abbrev CellReel (C : Hy Cell) (p : Hy ℝ) := Reel (C.rake p)

variable {C : Hy Cell} {p : Hy ℝ} {x : Hy RunField}

theorem High.section_poly [RakeBasic] (hp : High C p) (hc : BasicScale C)
    (J : SectionIds C p) : ↑J.card ≲[coarse] 1 := by
  have hn : ↑(C.rake p).n ≲[coarse] 1 := RakeBasic.count (hp.rakeScale hc) C.c.1
  have he : Ev ((J.card : ℝ) ≤ (C.rake p).n * Fintype.card WaveIx) := by
    apply Ev.of_forall
    intro
    exact_mod_cast (show J.card ≤ (C.rake p).n * Fintype.card WaveIx from by
      simpa only [Cell.PlayerId, Rake.Label, Fintype.card_prod, Fintype.card_fin]
        using Finset.card_le_univ J)
  have hnn : Ev (0 ≤ (J.card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [hn, he, hnn]

section
variable [Kit] [AlphaAPI] (hc : BasicScale C) (hp : High C p) (hx : Modest x)
include hc hp hx

theorem part_ok (J : SectionIds C p) :
    Ev (Tpath (C.part p x J)) ∧ (T C.R (C.part p x J) ≲[faint] 1) :=
  hx.packet C.scale (hp.rakeScale hc) J

theorem price_part (J : SectionIds C p) :
    T C.R (C.part p x J) ≲[faint] √(duesOn C p x J) := by
  by_cases hj : Ev (J.Nonempty)
  · have hl : Ev (floorFee ≤ duesOn C p x J) :=
      hj.mono fun e => dues_floor _ _ _ e
    have he := (part_ok hc hp hx J).1.mono fun e =>
      And.intro (T_nonneg C.R (C.part p x J)) (dues_price C p x e)
    have hd : lpNorm (deriv (C.part p x J)) 2 volume ≲[coarse] 1 :=
      hx.packet_deriv C.scale (hp.rakeScale hc) J
    ugrow [hl, he, hd, depth_small, floor_small, faint_coarse]
  · have he : Ev (T C.R (C.part p x J) = 0) := by
      filter_upwards [ev_not.mpr hj] with _ h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, C.part_empty, T_zero]
    ugrow [he]

theorem mass_part [RakeBasic] {A : Hy ℝ} (ha : 1 ≲[coarse] A)
    {J : SectionIds C p} (h : T C.R (C.part p x J) ≲[faint] A) :
    duesOn C p x J ≲[faint] A ^ 2 := by
  have he := (part_ok hc hp hx J).1.mono fun e =>
    And.intro (duesOn_nonneg C p x J) (dues_bound C p x e)
  ugrow [he, ha, h, hp.section_poly hc J, floor_small, faint_coarse]

end

/-! ## Label interface -/

/-- Reading the crowding and tracking tests on tags as crossing tests. -/
structure Codes (C : Hy Cell) (p : Hy ℝ) (tag : Names C p) : Prop where
  line (δ : ℝ) (hδ : δ = cross₁ ∨ δ = cross₂) (test : Hy Tag) (ht : Ev test.sound) :
    ∃ q : Hy (ℝ → S3), Ev (C.scale.Speed q δ ∧
      ∀ l ∈ C.players p, Crowds δ test (tag l) → l ∈ C.scale.crossings (C.rake p) q δ)
  path (q : Hy (ℝ → S3)) (hq : Admits C q) :
    Ev (∀ l ∈ C.players p, Tracks C q (tag l) →
      l ∈ C.scale.crossings (C.rake p) q cross₂)

/-- Single-label path to test. -/
structure Solo (C : Hy Cell) (p : Hy ℝ) (l : Handle C p) (a : Thread (C.rake p)) :
    Prop where
  relevant : Ev (l ∈ C.players p)
  path : Ev (Tpath a)
  bound : T C.R a ≲[faint] 1
  single : Ev (∀ t k, k ≠ l → a t k = 0)

/-- The single-label requirements. -/
structure Handles (C : Hy Cell) (p : Hy ℝ) (u : CellReel C p) (tag : Names C p) :
    Prop extends Codes C p tag where
  localize {l : Handle C p} {a : Thread (C.rake p)} (ha : Solo C p l a) :
    Located C p (tag l) (spool C p (u a))
  velocity {l : Handle C p} {a : Thread (C.rake p)} (ha : Solo C p l a) :
    VelocityCap p (spool C p (u a)) (tag l).v

variable {u : CellReel C p} {tag : Names C p}

variable [Kit]

/-- Ready reel: given the chorus of packet coefficients it makes
a movie capturing the wave field near the cell. -/
structure Ready (C : Hy Cell) (p : Hy ℝ) (u : CellReel C p) : Prop
    extends Recorded C p (C.rake p) u where
  wave {x : Hy RunField} (hx : Modest x) :
    Link (d := .cyl) C .all (C.P ^ (1.5 : ℝ))
      (toFn (rakeSquare p (wavePart x)))
      (capture C (u (C.chorus p x)))

/-! ## Issuing -/

section
variable [AlphaAPI]

theorem solo_part (hc : BasicScale C) (hp : High C p) (hx : Modest x)
    {l : Handle C p} (hl : Ev (l ∈ C.players p)) : Solo C p l (C.part p x {l}) where
  relevant := hl
  path := (part_ok hc hp hx {l}).1
  bound := (part_ok hc hp hx {l}).2
  single := .of_forall (fun t _ hk =>
    C.part_off _ _ (mt Finset.mem_singleton.mp hk) t)

variable [RakeBasic] [RakePositive]

-- Use the guaranteed nonempty player type here.

attribute [local instance] Cell.inh

theorem Handles.painted [LocalGeoAPI] [SnapFleetTorus]
    (h : Handles C p u tag) (hr : Recorded C p (C.rake p) u)
    (hc : Arena C) (hp : High C p) (hx : Modest x) :
    Painted C p (bass p (spool C p (u (C.chorus p x)))) (packBass C p x u tag) where
  card := hp.section_poly hc.scale (C.players p)
  total := hr.linear.mono fun e => (batch_bass C p x e tag (C.players p)).symm
  nonneg := .of_forall (fun _ _ => dues_nonneg ..)
  mass := by
    change duesOn C p x (C.players p) ≲[faint] 1
    simpa only [one_pow] using mass_part hc.scale hp hx (A := 1)
      (by ugrow []) (part_ok hc.scale hp hx (C.players p)).2
  price J _ := by
    have he : Ev (fare C.R p ((packBass C p x u tag).batch J) =
        fare C.R p (bass p (spool C p (u (C.part p x J))))) :=
      hr.linear.mono fun e => congrArg _ (batch_bass _ _ _ e _ _)
    change _ ≲[faint] √(duesOn C p x J)
    ugrow [he, hr.bass_bound (part_ok hc.scale hp hx J).1, price_part hc.scale hp hx J]
  pin l hl := by
    have hs := solo_part hc.scale hp hx hl
    exact (h.localize hs).bass_pin hc hp
      (by ugrow [hr.bass_bound hs.path, hs.bound]) (h.velocity hs)

section
variable [Pace] [Span] {i : HPane}

omit [RakePositive] in
theorem mass_crossing (hc : BasicScale C) (hp : High C p) (hs : Session i C.scale p)
    (hx : Modest x) (hd : Dispersed i (wavePart x))
    {δ} (hδ : δ = cross₁ ∨ δ = cross₂) {q : Hy (ℝ → S3)} (hq : Ev (C.scale.Speed q δ))
    {J : SectionIds C p}
    (hj : Ev (∀ l ∈ J, l ∈ C.scale.crossings (C.rake p) q δ)) :
    duesOn C p x J ≲[faint] N ^ (-δ / 10^9) := by
  classical
  let K : SectionIds C p := (C.scale.crossings (C.rake p) q δ).toFinset
  have hK : T C.R (C.part p x K) ≲[faint] voucher δ := by
    simp only [K, Cell.part, Set.coe_toFinset]
    exact hd.cross C.scale p hs q δ hδ hq
  have he : Ev (0 ≤ duesOn C p x J ∧ duesOn C p x J ≤ duesOn C p x K) :=
    hj.mono fun e => ⟨duesOn_nonneg .., duesOn_mono C p x (fun _ h => Set.mem_toFinset.mpr (e _ h))⟩
  have hv := voucher_scale hδ
  have lo : 1 ≲[coarse] voucher δ := by ugrow [hv, pitch_scale, faint_coarse]
  ugrow [hv, he, mass_part hc hp hx lo hK]

theorem Codes.spread (h : Codes C p tag) (u : CellReel C p)
    (hc : BasicScale C) (hp : High C p) (hs : Session i C.scale p)
    (hx : Modest x) (hd : Dispersed i (wavePart x)) :
    Spread C (packBass C p x u tag) where
  line δ hδ test ht J hJ := by
    obtain ⟨q, hq⟩ := h.line δ hδ test ht
    refine mass_crossing hc hp hs hx hd hδ (hq.mono (·.1)) (J := J) ?_
    filter_upwards [hq, hJ] with _ r e
    exact fun l hl => r.2 l (e.1 hl) (e.2 l hl)
  path q hq J hJ := by
    refine mass_crossing hc hp hs hx hd (.inr rfl) hq (J := J) ?_
    filter_upwards [h.path q hq, hJ] with _ r e
    exact fun l hl => r l (e.1 hl) (e.2 l hl)

/-- Issuing the wave side. -/
theorem Handles.issue [LocalGeoAPI] [SnapFleetTorus] (h : Handles C p u tag)
    (hr : Recorded C p (C.rake p) u)
    (hc : Arena C) (hp : High C p) (hs : Session i C.scale p)
    (hx : Modest x) {g : Prop} (hd : g → Dispersed i (wavePart x)) :
    Issued C p (spool C p (u (C.chorus p x))) g := by
  let a : Thread (C.rake p) := C.chorus p x
  have ha : Ev (Tpath a) ∧ (T C.R a ≲[faint] 1) :=
    part_ok hc.scale hp hx _
  apply issued_of_bass hc hp (.of_forall (cut_spool C p (u a)))
  · exact ⟨_, h.painted hr hc hp hx, fun hg => h.spread u hc.scale hp hs hx (hd hg)⟩
  · change fare C.R p (spool C p (u a)) ≲[faint] 1
    ugrow [hr.fare_bound ha.1, ha.2]
  · intro hg
    obtain ⟨v, hv, hv', hv''⟩ := (hd hg).driver C.scale p hs (hp.driver_freq hc.scale)
    apply hr.upper_discount hp ha.1 ha.2 hv _ hv''
    simp only [a, Cell.chorus_eq]
    exact hv'

end
end

/-! ## The elliptic side -/

variable [Stage] [KitSym] [LocalGeoAPI] [BaseAPI] [SnapFleetTorus]

omit [RakeData] in
theorem elliptic (hc : Arena C) (hp : High C p) {y : Hy RawField}
    (hy : Forecast p x y) {g : Prop} (hg : g → Discount p x) :
    ∃ v : Hy Signal, Ev (Continuous v) ∧
      Link (d := .cyl) C .all (C.P ^ 2) (toFn y) v ∧
      Issued C p (tape p (asEll v)) g := by
  let v : Hy Signal := pagePull C .cyl (toFn y)
  have hp' : Ev (Page.cyl.Per (toFn y)) := .of_forall (toFn_per y)
  have hy' := hy.price.lit.mono fun e => e.cont
  have hm := hy.price.lit.mono fun e => e.rep.memLp
  have hv : Ev (Continuous v) := hy'.mono fun e => pagePull_cont C .cyl e
  refine ⟨v, hv, link_pagePull_all hc hp' (by ugrow [hc.scale.fast, faint_coarse])
    (fun z => by ugrow [hy.price.point z, hp.high]), ?_⟩
  have h : lpNorm (asEll v) 2 tvol ≲ wnorm 1 y := by
    have h₀ : lpNorm v 2 tvol ≲ lpNorm (toFn y) 2 cylVol :=
      pagePull_rate C .cyl hy' hp' hm
    have h₁ : Ev (0 ≤ lpNorm (toFn y) 2 cylVol ∧ lpNorm (toFn y) 2 cylVol ≤ wnorm 1 y) :=
      hy.price.lit.mono fun e => ⟨lpNorm_nonneg, (lpNorm_le_wnorm_coeff e.rep.memLp).trans_eq
        (by rw [coeff_toFn e.fits])⟩
    have h₂ : Ev (0 ≤ lpNorm (asEll v) 2 tvol ∧
        lpNorm (asEll v) 2 tvol ≤ lpNorm v 2 tvol) :=
      hv.mono fun e => ⟨lpNorm_nonneg, asEll_lp e⟩
    ugrow [h₀, h₁, h₂]
  apply issued_ell hc hp (hv.mono fun e => memLp_tvol (asEll_cont e) _)
    (.of_forall (only_asEll p v))
  · ugrow [h, hy.price.l2]
  · intro hn
    ugrow [h, hp.pitch_sep, pitch_scale, hc.scale.radius, hp.fast,
      voucher_scale (.inl rfl), hy.discounted (hg hn)]

/-! ## Assembly of model input -/

variable [KernelAPI] [SnapAPI] [SlotAPI]

omit [RakeData] in
theorem input_of_wave (hc : InTune C) (hp : High C p) (hx : Modest x)
    {g : Prop} (hg : g → Discount p x)
    {w : Hy WaveView} (hw : Ev (Continuous w))
    (ln : Link (d := .cyl) C .all (C.P ^ (1.5 : ℝ))
      (toFn (rakeSquare p (wavePart x))) w)
    (hi : Issued C p (tape p (asWave w)) g) :
    ∃ l : Hy Clip, Candle C p .all x l ∧ Issued C p l g := by
  obtain ⟨y, hy⟩ := hx.forecast hp.one_le (by ugrow [hp.poly hc.scale])
  obtain ⟨v, hv, he, hi'⟩ := elliptic hc.toArena hp hy hg
  refine ⟨tape p (asWave w + asEll v), Candle.of_film hc hp hx hy ?_ ?_ ?_, ?_⟩
  · exact (hw.and hv).mono fun e => ((asWave_cont e.1).add (asEll_cont e.2)).measurable
  · exact ln.congr (.of_forall rfl) (.of_forall (waveFilm_add ..))
  · exact he.congr (.of_forall rfl) (.of_forall (ellFilm_add ..))
  · exact (Issued.add hc.scale hi hi').congr (.of_forall ((tape_lin p).map_add _ _))

variable [Pace] [Span] [RakeBasic] [RakePositive] [AlphaAPI]

/-- A ready reel with handles suffices to supply a profile. -/
theorem Ready.input {i : HPane} (hr : Ready C p u) (h : Handles C p u tag)
    (hc : InTune C) (hv : Valid i C) (hp : High C p) (hx : Tested i x) :
    ∃ l : Hy Clip, Candle C p .all x l ∧ Issued C p l (Lively i x) := by
  by_cases sf : Confined lam (N ^ (2 * zed)) x
  · exact ⟨0, Candle.soft hc.scale hp hx.modest (hp.soft_freq hc.scale) sf,
      issued_zero hc.toArena hp _⟩
  apply input_of_wave hc hp hx.modest _ _ (hr.wave hx.modest)
  · exact h.issue hr.toRecorded hc.toArena hp (hv.session hp) hx.modest
      (fun hg => (hg.either.resolve_left sf).1)
  · intro hg
    exact Or.inl (RBall.zero.congr ((hg.either.resolve_left sf).2.mono fun e => e.symm))
  · have ha : Ev (Tpath (C.chorus p x)) :=
      (part_ok hc.scale hp hx.modest (C.players p)).1
    exact (hr.movie ha).mono fun e => e.capture_cont

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
