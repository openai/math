module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The working cubes for the kernel estimates

Geometry and deformations of the chart coordinates. The same
cubes are used in the tie kernel bandwidth argument and in the ray
estimates (ADS Xflat and Xray). Recall that `focus` includes wrapping in time.

* `OnDeck.velocity` expresses frame velocity in the chart.
* `Deck`: uniform smooth jets and bounds for chart data at bounded
  coordinates; `gap_equiv` for changing frame in the aperture measure.
* `BeamPath.focus`, `BeamPath.curtain` for deformations as in Xflat.
* `Deck.back` returns from ambient coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.JGrow

open Ultra RM Matrix Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Metric geometry -/

variable [LocalGeoAPI]

namespace OnDeck

variable [Period] {c : Patch} {x : ESU}

omit [LocalGeoAPI] in
lemma valid (hx : OnDeck c x) : c.valid x := hx.1

omit [LocalGeoAPI] in
lemma norm_le (hx : OnDeck c x) : ‖c.focus x‖ ≤ 0.25 := hx.2

omit [LocalGeoAPI] in
lemma cube (hx : OnDeck c x) : ‖c.focus x‖ ≤ 25/64 :=
  hx.norm_le.trans (by norm_num)

lemma pt {X} (hx : ‖X‖ ≤ 0.25) : OnDeck c (c.pt X) :=
  ⟨c.valid_pt _, by rwa [c.focus_pt (hx.trans (by norm_num))]⟩

lemma round (hx : OnDeck c x) : cdist (c.pt (c.focus x)) x = 0 :=
  c.pt_focus hx.valid

lemma cont (hx : OnDeck c x) : ContinuousAt c.focus x :=
  (c.cdAt_focus hx.valid hx.cube).continuousAt

lemma off (hx : ¬ OnDeck c x) : ∀ᶠ x in 𝓝 x, ¬ OnDeck c x := by
  by_cases hx' : c.valid x ∧ ‖c.focus x‖ ≤ 25/64
  · have hn : 0.25 < ‖c.focus x‖ := not_le.mp (fun h => hx ⟨hx'.1, h⟩)
    exact ((c.cdAt_focus hx'.1 hx'.2).continuousAt.norm.eventually (lt_mem_nhds hn)).mono
      (fun y hy h => not_lt_of_ge h.norm_le hy)
  · exact (c.not_mem_cube hx').mono fun _ hy h => hy ⟨h.valid, h.cube⟩

lemma space_eq (hx : OnDeck c x) : (c.pt (c.focus x)).2 = x.2 :=
  (show (cylWrap _).2 = (cylWrap x).2 from congrArg Prod.snd ((cdist_zero_iff ..).mp hx.round))

end OnDeck

section
variable [Period]

lemma cdist_left {x y : ESU} (h : cdist x y = 0) (z : ESU) :
    cdist x z = cdist y z := by
  apply le_antisymm
  · simpa only [h, zero_add] using cdist_triangle x y z
  · simpa only [cdist_comm y x, h, zero_add] using cdist_triangle y x z

lemma cdist_right {x y : ESU} (h : cdist x y = 0) (z : ESU) :
    cdist z x = cdist z y := by rw [cdist_comm, cdist_left h, cdist_comm]

end

section
variable [HPeriod] {c : Hy Patch} {x y : Hy ESU}

lemma deck_dist (hx : Ev (OnDeck c x)) (hy : Ev (OnDeck c y)) :
    cdist x y ≐ ‖c.focus x - c.focus y‖ := by
  obtain ⟨C, -, h⟩ := Patch.dist_pt
  constructor <;>
    apply Bound.of_at C <;>
    filter_upwards [hx, hy] with i hx hy <;>
    rw [abs_of_nonneg (cdist_nonneg ..), abs_of_nonneg (norm_nonneg _),
      ← cdist_left hx.round y, ← cdist_right hy.round]
  · exact (h c _ _ hx.cube hy.cube).1
  · exact (h c _ _ hx.cube hy.cube).2

lemma deck_near {r t : ℝ} (hrt : r < t) (ht : t ≤ 0.25)
    (hx : Ev (c.valid x ∧ ‖c.focus x‖ ≤ r)) (h : cdist x y ≺ 1) :
    Ev (c.valid y ∧ ‖c.focus y‖ ≤ t) := by
  have hr := hrt.le.trans ht
  obtain ⟨ε, hε, hnear⟩ := Patch.near_pt (hr.trans (by norm_num)) hrt
  filter_upwards [hx, h.lt_mul hε] with i hx hd
  rw [abs_of_nonneg (cdist_nonneg ..), abs_one, mul_one] at hd
  obtain ⟨h1, h2⟩ := hnear c _ hx.2 y ((cdist_left (c.pt_focus hx.1) _).le.trans hd.le)
  exact ⟨h1, h2.le⟩

end

/-! ## Chart multiplier -/

namespace Tile

/-- The chart localization and half-density factor. -/
def trim (s : Tile) (X : V 4) := meshCap X * (s.chart.half X)⁻¹

lemma smooth_trim (s : Tile) : ContDiff ℝ ∞ s.trim :=
  contDiff_meshCap.mul (s.chart.contDiff_half.inv fun X => (s.chart.half_pos X).ne')

variable [Period] {s : Tile} {x : ESU}

omit [LocalGeoAPI] in
lemma curtain_eq (hx : s.chart.valid x) :
    s.curtain x = s.trim (s.chart.focus x) := by
  rw [curtain, Patch.pushFn, ite_eq_left hx, smul_eq_mul, mul_one, div_eq_mul_inv, trim]

lemma curtain_zero (hx : ¬ OnDeck s.chart x) : s.curtain x = 0 := by
  by_cases hv : s.chart.valid x
  · have hx' : 1 / 4 ≤ ‖s.chart.focus x‖ := by
      by_contra! hn
      exact hx ⟨hv, hn.le.trans (by norm_num)⟩
    rw [curtain_eq hv, trim, meshCap_eq_zero hx', zero_mul]
  · rw [curtain, Patch.pushFn, ite_eq_right hv]

lemma cm_curtain (s : Tile) : Cm ESU ∞ s.curtain := by
  refine s.chart.cm_pushFn ?_ le_rfl contDiff_meshCap (fun _ _ => contDiffAt_const)
  exact fun _ hx => meshCap_eq_zero ((show (1 : ℝ)/4 ≤ 25/64 by norm_num).trans hx.le)

lemma per_curtain (s : Tile) : Per s.curtain := s.chart.per_pushFn meshCap (fun _ => 1)

end Tile

/-! ## Velocity in coordinates -/

namespace OnDeck

variable [Period] {c : Patch}

omit [LocalGeoAPI] in
/-- Locally the time coordinate simply translates and rescales. -/
lemma time_near {x : ESU} (hx : OnDeck c x) :
    ∀ᶠ t in 𝓝 x.1, fold (t - c.t) / 8 = c.focus x 0 + (t - x.1) / 8 := by
  have h0 := (norm_le_pi_norm (c.focus x) 0).trans hx.norm_le
  rw [Patch.focus, vecT_zero, Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num)] at h0
  have h : |fold (x.1 - c.t) + (x.1 - x.1)| < Period.len / 2 := by
    rw [sub_self, add_zero, Period.len]
    linarith only [h0, Real.pi_gt_three,
      mul_le_mul_of_nonneg_left Period.valid Real.pi_pos.le]
  filter_upwards [(continuousAt_const.add (continuousAt_id.sub continuousAt_const)).abs.eventually
    (gt_mem_nhds h)] with t ht
  change |fold (x.1 - c.t) + (t - x.1)| < _ at ht
  rw [show t - c.t = x.1 - c.t + (t - x.1) by ring, ← fold_fold_add, fold_self ht,
    Patch.focus, vecT_zero, add_div]

lemma velocity {x : ℝ → ESU} {t : ℝ} (hx : OnDeck c (x t))
    {v : V 4} (ht : HasDerivAt (fun t => (x t).1) (v 0) t)
    (hs : HasDerivAt (fun t => (x t).2.1)
      (mulQ (packQ (space v) 0) (x t).2.1) t) :
    HasDerivAt (fun t => c.focus (x t)) ((c.freq (c.focus (x t)))ᵀ *ᵥ v) t := by
  refine hasDerivAt_pi.mpr (Fin.cases ?_ (fun j => ?_))
  · simp only [Patch.focus, vecT_zero, mulVec, dotProduct, transpose_apply,
      Patch.freq, Patch.block, of_apply, Fin.sum_univ_succ (n := 3), vecT_succ,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [inv_mul_eq_div]
    refine (((ht.sub_const (x t).1).div_const 8).const_add (c.focus (x t) 0)).congr_of_eventuallyEq ?_
    exact ht.continuousAt.eventually hx.time_near
  · simp only [Patch.focus, vecT_succ, mulVec, dotProduct, transpose_apply,
      Patch.freq, space_vecT, Patch.block, of_apply, Fin.sum_univ_succ (n := 3),
      vecT_zero, Pi.zero_apply, zero_mul, zero_add]
    have hloc := (((c.sp.cdAt_loc hx.valid).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).cmAt.apply j)
    have h := S3.hasDerivAt_basis (v := space v) hloc hs
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← c.sp.deriv_loc, c.sp.pt_loc hx.valid, mul_comm]
    rfl

end OnDeck

/-! ## Smooth jets of chart functions

Uniformity here is especially simple: the spatial chart index takes
only two values, and the time coordinate may be treated by translation.
-/

omit [LocalGeoAPI] in
lemma smooth_jet_of_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Budget) {f : E → F} (hf : ContDiff ℝ ∞ f)
    {x : Hy E} (hx : ‖x‖ ≲ 1) :
    SmoothJetAt b 1 f x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hx
  apply JAt.of_compact (isCompact_closedBall 0 C) (fun _ _ => hf.contDiffAt)
  exact hC.mono fun h => mem_closedBall_zero_iff.mpr ((le_abs_self _).trans h)

omit [LocalGeoAPI] in
private lemma spatial_choice (c : Hy Patch) : ∃ s : Patch, Ev (c.sp = s.sp) := by
  rcases ev_or.mp (show Ev (c.sp = ⟨true⟩ ∨ c.sp = ⟨false⟩) from
    .of_forall (by intro; cases c.sp with | mk b => cases b <;> simp)) with h | h
  · exact ⟨⟨⟨true⟩, 0⟩, h⟩
  · exact ⟨⟨⟨false⟩, 0⟩, h⟩

namespace Deck

variable (b : Budget) (c : Hy Patch) {X : Hy (V 4)} (hX : ‖X‖ ≲ 1)
include hX

omit [LocalGeoAPI] in
private lemma spatial_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Patch → V 4 → F) (he : ∀ c s : Patch, c.sp = s.sp → f c = f s)
    (hf : ∀ c, ContDiff ℝ ∞ (f c)) : SmoothJetAt b 1 (f c) X := by
  obtain ⟨s, hs⟩ := spatial_choice c
  exact (smooth_jet_of_bound b (hf s) hX).congr <|
    hs.mono fun h => Filter.EventuallyEq.of_eq (he c s h)

lemma pt_jet : SmoothJetAt b 1 (fun X => (c.pt X).2.1) X :=
  spatial_jet b c hX (fun s X => (s.pt X).2.1) (by intro _ _ h; unfold Patch.pt; simp only [h])
    fun s => cm_flat_iff.mp (sph.cm_incl.comp s.cd_pt.snd)

lemma freq_jet : SmoothJetAt b 1 c.freq X :=
  spatial_jet b c hX Patch.freq (by intro _ _ h; unfold Patch.freq; rw [h]) Patch.contDiff_freq

lemma cot_jet : SmoothJetAt b 1 c.cot X :=
  spatial_jet b c hX Patch.cot (by intro _ _ h; unfold Patch.cot; rw [h]) Patch.contDiff_cot

lemma half_jet : SmoothJetAt b 1 c.half X :=
  spatial_jet b c hX Patch.half (by intro _ _ h; unfold Patch.half; rw [h]) Patch.contDiff_half

lemma inv_half_jet : SmoothJetAt b 1 (fun X => (c.half X)⁻¹) X :=
  spatial_jet b c hX (fun c X => (c.half X)⁻¹) (by intro _ _ h; unfold Patch.half; rw [h])
    fun c => c.contDiff_half.inv fun X => (c.half_pos X).ne'

end Deck

lemma Tile.trim_jet (b : Budget) (s : Hy Tile) {X : Hy (V 4)} (hX : ‖X‖ ≲ 1) :
    SmoothJetAt b 1 s.trim X := by
  unfold trim
  jgrow [smooth_jet_of_bound b contDiff_meshCap hX, Deck.inv_half_jet b s.chart hX]

namespace Deck
open scoped Ultra.Grow

section
omit [LocalGeoAPI]

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) (x : Hy E) (y : Hy F) :
    ‖L x y‖ ≲ ‖x‖ * ‖y‖ := by
  refine .of_at ‖L‖ (.of_forall ?_)
  intro
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity), ← mul_assoc]
  exact L.le_opNorm₂ x y

variable {m n : Type} [Fintype m] [Fintype n]

lemma mv (A : Hy (Matrix m n ℝ)) (x : Hy (n → ℝ)) :
    ‖A *ᵥ x‖ ≲ ‖A‖ * ‖x‖ :=
  bilinear mulVecB A x

lemma dot (x y : Hy (n → ℝ)) :
    x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  have h : ‖x ⬝ᵥ y‖ ≲ ‖x‖ * ‖y‖ := bilinear dotProductB x y
  ugrow [h]

lemma on_segment {x y z : Hy E} (hz : Ev (z ∈ segment ℝ x y)) (c : Hy E) :
    Ev (‖z - c‖ ≤ ‖x - c‖ + ‖y - c‖) := by
  filter_upwards [hz] with i hz
  simp only [← dist_eq_norm]
  rw [← Metric.mem_closedBall]
  exact (convex_closedBall ..).segment_subset
    (Metric.mem_closedBall.mpr (le_add_of_nonneg_right dist_nonneg))
    (Metric.mem_closedBall.mpr (le_add_of_nonneg_left dist_nonneg)) hz

lemma segment_bound {x y z : Hy E} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) (hz : Ev (z ∈ segment ℝ x y)) :
    ‖z‖ ≲ 1 := by
  have t := on_segment hz 0
  simp only [sub_zero] at t
  ugrow [t, hx, hy]

lemma jet_comp_sub [CompleteSpace G]
    {b : Budget} {A B : Hy ℝ} {f g : Hy (E → F)} {h : Hy (F → G)} {x : Hy E}
    (hfg : SmoothJetAt b A (fun y => f y - g y) x)
    (hf : SmoothJetAt b 1 f x)
    (hg : SmoothJetAt b 1 g x)
    (hh : ∀ z : Hy F, Ev (z ∈ segment ℝ (f x) (g x)) → SmoothJetAt b B h z) :
    SmoothJetAt b (B * A) (fun y => h (f y) - h (g y)) x :=
  ⟨hfg.jet.comp_sub hf.jet hg.jet (fun z hz => (hh z hz).jet),
    ((hf.comp_left (hh (f x) (.of_forall (left_mem_segment ..)))).sub
      (hg.comp_left (hh (g x) (.of_forall (right_mem_segment ..))))).sm_if⟩

lemma jet_lip [CompleteSpace F] {b : Budget} {x y : Hy E} {h : Hy (E → F)} {B : Hy ℝ}
    (hh : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → AllJetAt b B h z) :
    ‖h x - h y‖ ≲[b] B * ‖x - y‖ :=
  (AllJetAt.comp_sub_centered (f := fun _ => x) (g := fun _ => y) (D := ℝ)
    (x := 0) (.const (.refl _)) (by simp only [sub_self]; exact .zero)
    (by simp only [sub_self]; exact .zero) hh).val

end

section
variable (c : Hy Patch) {X : Hy (V 4)} (hX : ‖X‖ ≲ 1)
include hX

lemma freq : ‖c.freq X‖ ≲ 1 := Budget.bound_base.mp (freq_jet .base c hX).val

lemma cot : ‖c.cot X‖ ≲ 1 := Budget.bound_base.mp (cot_jet .base c hX).val

lemma half : c.half X ≐ 1 := by
  ugrow [Budget.bound_base.mp (half_jet .base c hX).val,
    Budget.bound_base.mp (inv_half_jet .base c hX).val,
    show Ev (0 < c.half X) from .of_forall (c.half_pos _)]

lemma det_freq : (c.freq X).det ≐ 1 := by
  have h : Ev ((c.freq X).det * (c.cot X).det = 1) :=
    .of_forall (by intro; rw [← det_mul, Patch.freq_cot, det_one])
  ugrow [h, show Ev (|(c.cot X).det| = c.half X ^ 2) from .of_forall (c.det_cot _), half c hX]

lemma freq_lip {Y : Hy (V 4)} (hY : ‖Y‖ ≲ 1) :
    ‖c.freq X - c.freq Y‖ ≲ ‖X - Y‖ := by
  simpa only [Budget.bound_base, one_mul] using
    jet_lip (fun _ hz => (freq_jet .base c (segment_bound hX hY hz)).jet)

omit [LocalGeoAPI] hX in
lemma mv_equiv {A B : Hy (Mat 4 4)}
    (h : Ev (B * A = 1)) (ha : ‖A‖ ≲ 1) (hb : ‖B‖ ≲ 1) (v : Hy (V 4)) :
    ‖A *ᵥ v‖ ≐ ‖v‖ := by
  have e : Ev (‖B *ᵥ A *ᵥ v‖ = ‖v‖) := by
    filter_upwards [h] with i hi; rw [mulVec_mulVec, hi, one_mulVec]
  ugrow [e, mv B (A *ᵥ v), mv A v, ha, hb]

lemma freq_equiv (v : Hy (V 4)) : ‖c.freq X *ᵥ v‖ ≐ ‖v‖ :=
  mv_equiv (.of_forall (c.cot_freq X)) (freq c hX) (cot c hX) v

lemma cot_equiv (v : Hy (V 4)) : ‖c.cot X *ᵥ v‖ ≐ ‖v‖ :=
  mv_equiv (.of_forall (c.freq_cot X)) (cot c hX) (freq c hX) v

end

/-! ## Measuring an aperture in the chart -/

section
omit [LocalGeoAPI]

lemma rad_equiv {n : ℕ} (v : Hy (V n)) : rad v ≐ ‖v‖ :=
  ⟨.of_at (Real.sqrt n) (.of_forall (by
    intro
    rw [abs_of_nonneg (rad_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact rad_le _)), .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _))⟩

/-- Longitudinal coefficient along `π`. -/
def aln (ξ π : V 4) : ℝ := (ξ ⬝ᵥ π) / (π ⬝ᵥ π)

lemma axisGap_bound (ξ π : V 4) (c : ℝ) :
    axisGap ξ π ≤ 2 * ‖ξ - c • π‖ := by
  let b := aln ξ π
  have ho : (ξ - b • π) ⬝ᵥ π = 0 := by
    by_cases h : π = 0
    · simp [h]
    have hn : π ⬝ᵥ π ≠ 0 := rad_sq _ ▸ pow_ne_zero _ (mt rad_eq_zero.mp h)
    unfold b aln
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  calc
    _ ≤ rad (ξ - b • π) := norm_le_rad _
    _ ≤ rad (ξ - c • π) := by
      rw [show ξ - c • π = (ξ - b • π) + (b-c) • π by rw [sub_smul]; abel,
        ← sq_le_sq₀ (rad_nonneg _) (rad_nonneg _),
        rad_sq, rad_sq, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm ((b-c) • π) (ξ - _), dotProduct_smul, ho, smul_zero, add_zero,
        zero_add, ← rad_sq ((b-c) • π)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := by
      have h := rad_le (ξ - c • π)
      rw [show Real.sqrt (4 : ℕ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h
      exact h

lemma aln_bound (ξ π : Hy (V 4)) :
    aln ξ π * ‖π‖ ≲ ‖ξ‖ := by
  unfold aln
  ugrow [dot ξ π, show Ev (rad π ^ 2 = π ⬝ᵥ π) from .of_forall (rad_sq _), rad_equiv π]

lemma gap (ξ π : Hy (V 4)) (c : Hy ℝ) :
    axisGap ξ π ≲ ‖ξ - c • π‖ :=
  .of_at 2 (.of_forall (by
    intro
    rw [abs_of_nonneg (show 0 ≤ axisGap ξ π from norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact axisGap_bound ..))

lemma gap_small (ξ π : Hy (V 4)) : axisGap ξ π ≲ ‖ξ‖ := by
  simpa only [zero_smul, sub_zero] using gap ξ π 0

/-- Changing frame both in the frequency variable and on the axis. -/
lemma gap_mul {A : Hy (Mat 4 4)} (h : ‖A‖ ≲ 1) (ξ π : Hy (V 4)) :
    axisGap (A *ᵥ ξ) (A *ᵥ π) ≲ axisGap ξ π := by
  refine (gap (A *ᵥ ξ) (A *ᵥ π) (aln ξ π)).trans ?_
  simp only [← mulVec_smul, ← mulVec_sub]
  exact (mv A _).trans (show ‖A‖ * axisGap ξ π ≲ _ by ugrow [h])

lemma gap_equiv {A B : Hy (Mat 4 4)} (h : Ev (B * A = 1)) (ha : ‖A‖ ≲ 1) (hb : ‖B‖ ≲ 1)
    (ξ π : Hy (V 4)) :
    axisGap (A *ᵥ ξ) (A *ᵥ π) ≐ axisGap ξ π := by
  refine ⟨gap_mul ha _ _, (Bound.of_ev_eq ?_).trans (gap_mul hb _ _)⟩
  filter_upwards [h] with i hi
  rw [mulVec_mulVec, mulVec_mulVec, hi, one_mulVec, one_mulVec]

end

end Deck

/-! ## The ambient formulation -/

namespace Deck

def back (x : ℝ × V 4) : ESU := (x.1, sph.toSph x.2)

omit [LocalGeoAPI] in
lemma back_val (x : ESU) : back (x.1, x.2.1) = x :=
  Prod.ext rfl (sph.toSph_incl x.2)

omit [LocalGeoAPI] in
lemma cd_back (x : ESU) :
    CdAt (line ×ᵐ flat 4) ESU ∞ back (x.1, x.2.1) :=
  CdAt.prodMap _ reg_line.id.cdAt (sph.cdAt_toSph (sph.incl_ne_zero x.2))

omit [LocalGeoAPI] in
lemma cd_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ESU} {f : ESU → E}
    (hf : CmAt ESU ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => f (back z)) (x.1, x.2.1) :=
  (cmAt_iff_contDiffAt (line ×ᵐ flat 4)).mp <|
    CmAt.comp _ (by rwa [back_val]) (cd_back x)

end Deck

lemma OnDeck.smooth [Period] {c : Patch} {x : ESU} (hx : OnDeck c x) :
    ContDiffAt ℝ ∞ (fun z => c.focus (Deck.back z)) (x.1, x.2.1) :=
  Deck.cd_lift (c.cdAt_focus hx.valid hx.cube).cmAt

/-! ## Deformations in physical space and induced chart jets -/

omit [LocalGeoAPI] in
lemma deck_bound [HPeriod] {x : Hy ESU} {c : Hy Patch} (hx : Ev (OnDeck c x)) :
    ‖c.focus x‖ ≲ 1 :=
  bound_one_iff.mpr ⟨_, hx.mono (fun h => (abs_of_nonneg (norm_nonneg _)).le.trans h.norm_le)⟩

namespace BeamPath

variable {b : Budget} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy (E → ESU)}

omit [LocalGeoAPI] in
lemma cont (hx : BeamPath b x) : Ev (ContinuousAt x 0) :=
  (JAt.sm hx).mono fun h =>
    have ht : ContinuousAt (fun u => (x u).1) 0 := by
      simpa only [sub_add_cancel] using h.continuousAt.fst.add_const (x 0).1
    ht.prodMk (tendsto_subtype_rng.mpr h.continuousAt.snd)

variable [HPeriod] {c : Hy Patch}

private lemma spatial_pull {p : Hy ESU} (h : Ev (OnDeck c p)) :
    SmoothJetAt b 1 (c.sp.loc ∘ sph.toSph) p.2.1 := by
  obtain ⟨s, hs⟩ := spatial_choice c
  suffices hx : SmoothJetAt b 1 (s.sp.loc ∘ sph.toSph) p.2.1 from
    hx.congr (hs.mono fun hh => .of_eq (by rw [hh]))
  have kc : Continuous (fun X => sph.incl (s.pt X).2) :=
    continuous_subtype_val.comp s.cd_pt.continuous.snd
  refine JAt.of_compact ((isCompact_closedBall (0 : V 4) 0.25).image kc) ?_ ?_
  · rintro _ ⟨X, -, rfl⟩
    exact cdAt_flat_iff.mp <| CdAt.comp _ (s.sp.cdAt_loc (by
      rw [sph.toSph_incl]
      exact s.valid_pt _)) (sph.cdAt_toSph (sph.incl_ne_zero _))
  · filter_upwards [h, hs] with i h hs
    refine ⟨_, mem_closedBall_zero_iff.mpr h.norm_le, ?_⟩
    change sph.incl (s.sp.pt _) = sph.incl p.2
    rw [← hs]
    exact congrArg sph.incl h.space_eq

lemma focus (hx : BeamPath b x) (h : Ev (OnDeck c (x 0))) :
    CapJet b 1 (fun u => c.focus (x u)) := by
  have hs : CapJet b 1 (fun u => c.sp.loc (x u).2) :=
    ((JAt.snd hx).comp_left (spatial_pull h)).congr (.of_forall (.of_eq (by
      funext u
      exact congrArg c.sp.loc (sph.toSph_incl _).symm)))
  refine JAt.pi (Fin.cases ?_ (fun i => ?_))
  · have hc : CapJet b 1 (fun (_ : E) => c.focus (x 0)) :=
      .const (b.of_bound (deck_bound h))
    have hd : CapJet b 1 (fun u => ((x u).1 - (x 0).1) / 8) := by
      jgrow [JAt.fst hx]
    apply ((hc.apply 0).add hd).congr
    filter_upwards [h, hx.cont] with i h hc
    exact hc.fst.eventually h.time_near
  · simp only [Patch.focus, vecT_succ]
    exact hs.apply i

lemma curtain (hx : BeamPath b x) (s : Hy Tile) :
    CapJet b 1 (fun u => s.curtain (x u)) := by
  by_cases h : Ev (OnDeck s.chart (x 0))
  · apply ((hx.focus h).comp_left (Tile.trim_jet b s (deck_bound h))).congr
    filter_upwards [h, hx.cont] with i h hc
    exact (hc.eventually (s.chart.isOpen_valid.mem_nhds h.valid)).mono fun _ hu =>
      Tile.curtain_eq hu
  · apply JAt.zero.congr
    filter_upwards [ev_not.mpr h, hx.cont] with i h hc
    exact (hc.eventually (OnDeck.off h)).mono fun _ hu => Tile.curtain_zero hu

end BeamPath

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
