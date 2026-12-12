import OAI.Geometry.ExoticSphere.CrossingBounds.CrossingProfile
import OAI.Geometry.Skein.FramedInsertion.MovingSlots

/-!
A smooth change of transverse width and rounding put the template legs into the crossing chart.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.WeightedTangle.Crossing (displacementProfile)

/-! A smooth sign. -/

def polar (x : ℝ) := Real.smoothTransition x - Real.smoothTransition (-x)

lemma polar_neg (x : ℝ) : polar (-x) = -polar x := by
  simp [polar]

lemma polar_right {x : ℝ} (h : 1 ≤ x) : polar x = 1 := by
  rw [polar, Real.smoothTransition.one_of_one_le h,
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma polar_left {x : ℝ} (h : x ≤ -1) : polar x = -1 := by
  rw [← neg_neg x, polar_neg, polar_right (by linarith)]

lemma polar_smooth : ContDiff ℝ ∞ polar :=
  Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma polar_bound (x : ℝ) : |polar x| ≤ 1 :=
  abs_le.mpr ⟨(by linarith : (-1 : ℝ) ≤ 0-1).trans
    (sub_le_sub (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)),
    (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩

lemma polar_mono : Monotone polar :=
  fun _ _ h => sub_le_sub (Real.smoothTransition.monotone h)
    (Real.smoothTransition.monotone (neg_le_neg h))

def widthCorrection (u : ℝ) := polar (8*u) * (u - displacementProfile u)

lemma widthCorrection_smooth : ContDiff ℝ ∞ widthCorrection :=
  (polar_smooth.comp (by fun_prop)).mul (contDiff_id.sub Crossing.displacementProfile_smooth)

lemma widthCorrection_zero {u : ℝ} (h : |u| ≤ 1/4) : widthCorrection u = 0 := by
  rw [widthCorrection, Crossing.displacementProfile_id h, sub_self, mul_zero]

lemma widthCorrection_right {u : ℝ} (h : 0 ≤ u) :
    widthCorrection u = u - displacementProfile u := by
  by_cases b : u ≤ 1/4
  · have a := (abs_of_nonneg h).trans_le b
    rw [widthCorrection_zero a, Crossing.displacementProfile_id a, sub_self]
  · rw [widthCorrection, polar_right (by linarith), one_mul]

lemma widthCorrection_neg (u : ℝ) : widthCorrection (-u) = widthCorrection u := by
  rw [widthCorrection, mul_neg, polar_neg, Crossing.displacementProfile_neg, widthCorrection]; ring

lemma l_abs (u : ℝ) : displacementProfile |u| = |displacementProfile u| := by
  rcases lt_trichotomy u 0 with h|rfl|h
  · have k := (Crossing.displacementProfile_range (neg_pos.mpr h)).1
    rw [Crossing.displacementProfile_neg] at k
    rw [abs_of_neg h, Crossing.displacementProfile_neg, abs_of_neg (by linarith)]
  · simp [Crossing.displacementProfile_zero]
  · rw [abs_of_pos h, abs_of_pos (Crossing.displacementProfile_range h).1]

lemma widthCorrection_eq (u : ℝ) : widthCorrection u = |u| - |displacementProfile u| := by
  have h : widthCorrection u = widthCorrection |u| := by cases abs_cases u with
    | inl p => rw [p.1]
    | inr p => rw [p.1,widthCorrection_neg]
  rw [h, widthCorrection_right (abs_nonneg _), l_abs]

lemma widthCorrection_nonneg (u : ℝ) : 0 ≤ widthCorrection u := by
  rcases eq_or_ne u 0 with rfl|n
  · rw [widthCorrection_zero (by norm_num)]
  rw [widthCorrection_eq, ← l_abs]
  exact sub_nonneg.mpr (Crossing.displacementProfile_range (abs_pos.mpr n)).2.1

private lemma exists_smallScale :
    ∃ q : ℝ, 0 < q ∧ ∀ u : ℝ, 1/4 ≤ u → 4*q < displacementProfile u := by
  obtain ⟨v, hv, h⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ)/4 ≤ 1)) Crossing.displacementProfile_smooth.continuous.continuousOn
  have lv := Crossing.displacementProfile_range (show 0 < v by linarith [hv.1])
  refine ⟨displacementProfile v/8, by linarith [lv.1], fun u hu => ?_⟩
  apply lt_of_lt_of_le (show 4*(displacementProfile v/8) < displacementProfile v by linarith [lv.1])
  by_cases b : u ≤ 1
  · exact h ⟨hu, b⟩
  · rw [Crossing.displacementProfile_far (x := u) (by linarith)]
    exact lv.2.2

private def smallScale := exists_smallScale.choose

private lemma smallScale_pos : 0 < smallScale := exists_smallScale.choose_spec.1

def perturb (u v : ℝ) := v + widthCorrection u * polar (v/smallScale)/4

lemma perturb_neg (u v) : perturb u (-v) = - perturb u v := by
  rw [perturb, neg_div, polar_neg, perturb]; ring

lemma perturb_neg_left (u v) : perturb (-u) v = perturb u v := by
  rw [perturb, widthCorrection_neg, perturb]

lemma perturb_bound (u v) : |perturb u v| ≤ |v| + |u|/4 := by
  have := abs_add_le v (widthCorrection u * polar (v/smallScale)/4)
  rw [abs_div, abs_mul, abs_of_nonneg (widthCorrection_nonneg u),
    abs_of_pos (by norm_num : (0:ℝ)<4)] at this
  refine this.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num)))
  exact (mul_le_of_le_one_right (widthCorrection_nonneg u) (polar_bound _)).trans
    ((widthCorrection_eq u).trans_le (sub_le_self _ (abs_nonneg _)))

private lemma mono_corr (u) : Monotone (fun v => widthCorrection u * polar (v/smallScale)/4) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (polar_mono (div_le_div_of_nonneg_right h smallScale_pos.le))
      (widthCorrection_nonneg u)) (by norm_num)

lemma perturb_strict (u) : StrictMono (perturb u) :=
  fun _ _ h => add_lt_add_of_lt_of_le h (mono_corr u h.le)

lemma positive_perturb (u) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation (perturb u) := by
  let f (v : ℝ) := widthCorrection u * polar (v/smallScale)/4
  have s : ContDiff ℝ ∞ f :=
    (contDiff_const.mul (polar_smooth.comp (by fun_prop))).div_const 4
  change Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
    Manifold.Orientation.realOrientation (fun v : ℝ => v + f v)
  apply Manifold.Orientation.positive_real (contDiff_id.add s)
  intro x
  rw [deriv_fun_add (by fun_prop) (s.differentiable (by simp) x), deriv_id]
  exact add_pos_of_pos_of_nonneg zero_lt_one ((mono_corr u).deriv_nonneg)

lemma perturb_smooth : ContDiff ℝ ∞ (Function.uncurry perturb) :=
  contDiff_snd.add (((widthCorrection_smooth.comp contDiff_fst).mul
    (polar_smooth.comp (contDiff_snd.div_const _))).div_const _)

lemma perturb_comp_smoothAt {k : ℕ} {A : OpenManifold k} {u v : A.X → ℝ} {x}
    (h : SmoothAt A R u x) (l : SmoothAt A R v x) :
    SmoothAt A R (fun y => perturb (u y) (v y)) x :=
  (h.prodVec l).post _ perturb_smooth R.atlas.dim

private lemma perturb_germ_pos (u : ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (u, displacementProfile u/4), perturb z.1 z.2 = z.2 +
      (z.1 - displacementProfile z.1)/4 := by
  by_cases h : |u| < 1/4
  · filter_upwards [(continuous_fst.abs.continuousAt (x := (u, displacementProfile u/4))).eventually
      (gt_mem_nhds h)] with z hz
    rw [perturb, widthCorrection_zero hz.le, Crossing.displacementProfile_id hz.le]; ring
  rcases le_total 0 u with p|p
  · rw [abs_of_nonneg p, not_lt] at h
    have hu := exists_smallScale.choose_spec.2 u h
    change 4*smallScale < displacementProfile u at hu
    filter_upwards [prod_mem_nhds (lt_mem_nhds (show 0 < u by linarith))
      (lt_mem_nhds (show smallScale < displacementProfile u/4 by linarith))] with z hz
    rw [perturb, widthCorrection_right hz.1.le, polar_right
        ((one_le_div smallScale_pos).mpr hz.2.le)]
    ring
  · rw [abs_of_nonpos p, not_lt] at h
    have hu := exists_smallScale.choose_spec.2 (-u) h
    rw [Crossing.displacementProfile_neg] at hu
    change 4*smallScale < -displacementProfile u at hu
    filter_upwards [prod_mem_nhds (gt_mem_nhds (show u < 0 by linarith))
      (gt_mem_nhds (show displacementProfile u/4 < -smallScale by linarith))] with z hz
    rw [perturb, ← widthCorrection_neg, widthCorrection_right (neg_nonneg.mpr hz.1.le),
        Crossing.displacementProfile_neg,
      polar_left ((div_le_iff₀ smallScale_pos).mpr (by simpa using hz.2.le))]
    ring

lemma perturb_germ {s : ℝ} (hs : s^2 = 1) (u : ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (u, s * displacementProfile u / 4),
      perturb z.1 z.2 = z.2 + s * (z.1 - displacementProfile z.1)/4 := by
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  · simpa using perturb_germ_pos u
  · have t : Tendsto (fun z : ℝ × ℝ => (z.1, -z.2))
        (𝓝 (u, -1 * displacementProfile u / 4)) (𝓝 (u, displacementProfile u / 4)) := by
      simpa [ContinuousAt, neg_div] using (continuous_fst.prodMk
        continuous_snd.neg).continuousAt (x := (u, -1 * displacementProfile u / 4))
    filter_upwards [t.eventually (perturb_germ_pos u)] with z hz
    rw [perturb_neg] at hz
    linarith

lemma perturb_leg {s : ℝ} (hs : s^2 = 1) (u) :
    perturb u (s * displacementProfile u / 4) = s * u / 4 :=
  (perturb_germ hs u).self_of_nhds.trans (by ring)

private def patch (x : ℝ) := Real.smoothTransition (2-32*x)

private lemma patch_smooth : ContDiff ℝ ∞ patch :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma patch_deriv (x : ℝ) : deriv patch x ≤ 0 :=
  Antitone.deriv_nonpos fun _ _ h => Real.smoothTransition.monotone (by linarith)

private lemma exists_roundingScale : ∃ a : ℝ, 0 < a ∧ a ≤ 1/64 ∧
    ∀ x, 0 ≤ x → 0 ≤ 1 + a * deriv patch x := by
  obtain ⟨v, _, k⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (patch_smooth.continuous_deriv (by simp)).continuousOn
  let t := 64 - deriv patch v
  have b : 64 ≤ t := by dsimp [t]; linarith [patch_deriv v]
  have p : 0 < t := by linarith
  refine ⟨1/t, one_div_pos.mpr p, one_div_le_one_div_of_le (by norm_num) b,
    fun x hx => ?_⟩
  by_cases r : x ≤ 1
  · rw [div_mul_eq_mul_div, one_mul]
    have z : -1 ≤ deriv patch x / t := by
      apply (le_div_iff₀ p).mpr
      dsimp only [t]
      linarith [show deriv patch v ≤ deriv patch x from k (show x ∈ Icc _ _ from ⟨hx, r⟩)]
    linarith
  · have e : patch =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [lt_mem_nhds (not_le.mp r)] with y hy
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [e.deriv_eq]

private def roundingScale := exists_roundingScale.choose

def curve (u : ℝ) := √(u^2 + roundingScale * Crossing.bump u)

def roundingWidth := √roundingScale

private lemma roundingScale_pos : 0 < roundingScale := exists_roundingScale.choose_spec.1

private lemma roundingScale_le : roundingScale ≤ 1/64 := exists_roundingScale.choose_spec.2.1

lemma roundingWidth_pos : 0 < roundingWidth := Real.sqrt_pos.mpr roundingScale_pos

lemma roundingWidth_small : roundingWidth ≤ 1/8 :=
  (Real.sqrt_le_iff.mpr ⟨by norm_num, roundingScale_le.trans (by norm_num)⟩)

private lemma curve_base (u : ℝ) : roundingScale ≤ u^2 + roundingScale * Crossing.bump u := by
  by_cases h : |u| ≤ 1/8
  · rw [Crossing.bump_one h]; linarith [sq_nonneg u]
  · exact roundingScale_le.trans
      (by nlinarith [sq_abs u, mul_nonneg roundingScale_pos.le (Crossing.bump_nonneg u)])

lemma curve_roundingWidth (u : ℝ) : roundingWidth ≤ curve u :=
  Real.sqrt_le_sqrt (curve_base u)

lemma curve_pos (u : ℝ) : 0 < curve u := roundingWidth_pos.trans_le (curve_roundingWidth u)

lemma curve_smooth : ContDiff ℝ ∞ curve :=
  ((contDiff_id.pow 2).add (contDiff_const.mul Crossing.bump_smooth)).sqrt
    (fun u => (roundingScale_pos.trans_le (curve_base u)).ne')

lemma curve_far {u : ℝ} (h : 1/4 ≤ |u|) : curve u = |u| := by
  rw [curve, Crossing.bump_zero h, mul_zero, add_zero, Real.sqrt_sq_eq_abs]

lemma curve_ge (u : ℝ) : |u| ≤ curve u :=
  (Real.sqrt_sq_eq_abs u).symm.trans_le (Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (mul_nonneg roundingScale_pos.le (Crossing.bump_nonneg u))))

private lemma curve_speed (u : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, deriv curve u = u * r / curve u := by
  refine ⟨_, ⟨exists_roundingScale.choose_spec.2.2 (u^2) (sq_nonneg _),
    add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos roundingScale_pos.le (patch_deriv _))⟩, ?_⟩
  have d : HasDerivAt (fun x : ℝ => x^2) (2*u) u := by
    simpa using! (hasDerivAt_id' u).pow 2
  have p := (patch_smooth.differentiable (by simp) (u^2)).hasDerivAt.comp u d
  have q := ((d.add (p.const_mul roundingScale)).sqrt
      (roundingScale_pos.trans_le (curve_base u)).ne').deriv
  change deriv curve u =
    (2*u + roundingScale * (deriv patch (u^2) * (2*u))) / (2*curve u) at q
  rw [q]
  change _ = u * (1 + roundingScale * deriv patch (u^2)) / curve u
  field_simp [ne_of_gt (curve_pos u)]

lemma curve_deriv_bound (u : ℝ) : |deriv curve u| ≤ 1 := by
  obtain ⟨r, h, e⟩ := curve_speed u
  rw [e, abs_div, abs_mul, abs_of_nonneg h.1, abs_of_pos (curve_pos u),
    div_le_one (curve_pos u)]
  exact (mul_le_of_le_one_right (abs_nonneg _) h.2).trans (curve_ge u)

lemma curve_turn {s u : ℝ} (hs : s^2 = 1) (h : s * deriv curve u < 0) :
    roundingWidth ≤ |u - s * curve u| := by
  obtain ⟨r, b, e⟩ := curve_speed u
  rw [e, ← mul_div_assoc, ← mul_assoc, div_lt_iff₀ (curve_pos u), zero_mul] at h
  have n : s*u < 0 :=
    lt_of_not_ge fun g => h.not_ge (mul_nonneg g b.1)
  apply (curve_roundingWidth u).trans
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  · linarith [neg_le_abs (u - 1 * curve u)]
  · linarith [le_abs_self (u - -1 * curve u)]

def lowerCurve (u : ℝ) := curve u - widthCorrection u

lemma lowerCurve_smooth : ContDiff ℝ ∞ lowerCurve := curve_smooth.sub widthCorrection_smooth

lemma lowerCurve_far {u : ℝ} (h : 1/4 ≤ |u|) : lowerCurve u = |displacementProfile u| := by
  rw [lowerCurve, curve_far h, widthCorrection_eq]; ring

lemma lowerCurve_high {u : ℝ} (h : 3/4 ≤ |u|) : lowerCurve u = 1/2 := by
  rw [lowerCurve_far (by linarith : (1:ℝ)/4 ≤ |u|),← l_abs,Crossing.displacementProfile_far h]

lemma lowerCurve_pos (u : ℝ) : 0 < lowerCurve u := by
  rcases le_total |u| (1/4) with h|h
  · rw [lowerCurve, widthCorrection_zero h, sub_zero]; exact curve_pos _
  · rw [lowerCurve_far h, ← l_abs]
    exact (Crossing.displacementProfile_range (by linarith : (0:ℝ) < |u|)).1

lemma lowerCurve_le (u : ℝ) : lowerCurve u ≤ 1/2 := by
  rcases le_total |u| (1/4) with h|h
  · rw [lowerCurve, widthCorrection_zero h, sub_zero, curve]
    have k := mul_le_of_le_one_right roundingScale_pos.le (Crossing.bump_le_one u)
    exact Real.sqrt_le_iff.mpr
      ⟨by norm_num, by nlinarith [roundingScale_le, sq_abs u, abs_nonneg u]⟩
  · rw [lowerCurve_far h]; exact Crossing.displacementProfile_abs u

lemma perturb_lowerCurve {s : ℝ} (hs : s^2 = 1) (u : ℝ) :
    perturb u (s * lowerCurve u / 4) = s * curve u / 4 := by
  rcases le_total |u| (1/4) with h|h
  · rw [perturb, lowerCurve, widthCorrection_zero h]; ring
  · have q : perturb u = perturb |u| := by
      funext
      rcases abs_cases u with h|h
      · rw [h.1]
      · rw [h.1, perturb_neg_left]
    rw [lowerCurve_far h, ← l_abs, curve_far h, q]
    exact perturb_leg hs _

end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

def axialCoord (q : PortCoordinates) := q.2

def widthCoord (q : PortCoordinates) := (axes q.1).1

def heightCoord (q : PortCoordinates) := (axes q.1).2

def planarCoords (q : PortCoordinates) := (widthCoord q, axialCoord q)

lemma cadence_ext {p q : PortCoordinates} (h : axialCoord p = axialCoord q)
    (l : widthCoord p = widthCoord q) (k : heightCoord p = heightCoord q) : p = q :=
  Prod.ext (axes.injective (Prod.ext l k)) h

lemma axialCoord_tangentMap (q w : PortCoordinates) :
    TangentMap PortSpace R axialCoord q w (axialCoord w) :=
  (TangentMap.self (A := PortSpace) q w).snd

lemma widthCoord_tangentMap (q w : PortCoordinates) :
    TangentMap PortSpace R widthCoord q w (widthCoord w) :=
  (TangentMap.self (A := PortSpace) q w).fst.toAxes.fst

lemma heightCoord_tangentMap (q w : PortCoordinates) :
    TangentMap PortSpace R heightCoord q w (heightCoord w) :=
  (TangentMap.self (A := PortSpace) q w).fst.toAxes.snd

lemma axialCoord_smooth (q : PortCoordinates) : SmoothAt PortSpace R axialCoord q :=
  (axialCoord_tangentMap q 0).smooth

lemma widthCoord_smooth (q : PortCoordinates) : SmoothAt PortSpace R widthCoord q :=
  (widthCoord_tangentMap q 0).smooth

lemma heightCoord_smooth (q : PortCoordinates) : SmoothAt PortSpace R heightCoord q :=
  (heightCoord_tangentMap q 0).smooth

abbrev InChartImage (q : PortCoordinates) := q ∈ range interiorCoords

structure InBox (q : PortCoordinates) : Prop where
  u : |axialCoord q| < 2
  v : |widthCoord q| < 2
  z : |heightCoord q| < 2

lemma InBox.near {q : PortCoordinates} (h : InBox q) : ∀ᶠ p in 𝓝 q, InBox p := by
  filter_upwards [(show ContinuousAt axialCoord q from (axialCoord_smooth
          q).continuous).abs.eventually (gt_mem_nhds h.u),
    (show ContinuousAt widthCoord q from (widthCoord_smooth q).continuous).abs.eventually (gt_mem_nhds h.v),
    (show ContinuousAt heightCoord q from (heightCoord_smooth q).continuous).abs.eventually (gt_mem_nhds h.z)] with p u v z using ⟨u, v, z⟩

lemma norm_transverse (q : PortCoordinates) :
    ‖q.1‖^2 = widthCoord q ^ 2 + heightCoord q ^ 2 := by
  simpa [Fin.sum_univ_two] using! EuclideanSpace.norm_sq_eq q.1

lemma inChartImage_iff {q : PortCoordinates} :
    InChartImage q ↔ |axialCoord q| < 1 ∧ ‖q.1‖ < 1 := by
  rw [abs_lt, ← mem_ball_zero_iff]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p.2.prop, p.1.prop⟩
  · rintro ⟨a, b⟩
    exact ⟨(⟨q.1, b⟩, ⟨q.2, a⟩), rfl⟩

lemma InChartImage.mem {q} (h : InChartImage q) : q ∈ K := by
  obtain ⟨p, rfl⟩ := h
  exact interiorCoords_mem p

lemma cap_axialCoord {q : PortCoordinates} (h : q ∈ K) : |axialCoord q| ≤ 1 := abs_le.mpr h.2

lemma widthCoord_le (q : PortCoordinates) : |widthCoord q| ≤ ‖q.1‖ := PiLp.norm_apply_le q.1 0

lemma heightCoord_le (q : PortCoordinates) : |heightCoord q| ≤ ‖q.1‖ := PiLp.norm_apply_le q.1 1

lemma cap_transverse {q : PortCoordinates} (h : q ∈ K) : ‖q.1‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp h.1

lemma cap_widthCoord {q : PortCoordinates} (h : q ∈ K) : |widthCoord q| ≤ 1 := (widthCoord_le q).trans (cap_transverse h)

lemma cap_heightCoord {q : PortCoordinates} (h : q ∈ K) : |heightCoord q| ≤ 1 := (heightCoord_le q).trans (cap_transverse h)

lemma inBox {q} (h : q ∈ K) : InBox q :=
  ⟨lt_of_le_of_lt (cap_axialCoord h) one_lt_two,
    lt_of_le_of_lt (cap_widthCoord h) one_lt_two, lt_of_le_of_lt (cap_heightCoord h) one_lt_two⟩

lemma tangentMap_raw (p : Box.X) (w : PortCoordinates) :
    TangentMap Box PortSpace interiorCoords p w w :=
  (TangentMap.fst (TangentMap.self (A := Box) p w) |>.outgoingResolution
    (⟨(plate_localDiffeoAt p.1).smoothAt, DFunLike.congr_fun
      (show derivAt Manifold.Collars.planeDisk.toOpenManifold Sheet Subtype.val p.1 =
          ContinuousLinearMap.id ℝ _ from
        mfderiv_extChartAt_self (I := Manifold.Collars.planeDisk.atlas.I) (x := p.1)) w.1⟩)).pair
    (TangentMap.self (A := Box) p w).snd.scalar

def ht (p : ThickenedPage.X) : ℝ := 100 * p.2.val

def toBand (s : ℝ) : Band :=
  if h : s/100 ∈ Band then ⟨_, h⟩ else ⟨0, by constructor <;> norm_num⟩

def torusPoint (m : ℕ) (y x s : ℝ) : ThickenedPage.X := ((angle m y, angle m x), toBand s)

lemma thickenedPage_ext {p q : ThickenedPage.X} (y : p.1.1 = q.1.1) (x : p.1.2 = q.1.2)
    (h : ht p = ht q) : p = q :=
  Prod.ext (Prod.ext y x) (Subtype.ext (mul_left_cancel₀ (by norm_num) h))

lemma toBand_val {s : ℝ} (h : |s| < 100) : (toBand s).val = s/100 := by
  rw [toBand, dite_eq_left (show s/100 ∈ Band by constructor <;> linarith [abs_lt.mp h])]

lemma ht_toBand (m y x) {s : ℝ} (h : |s| < 100) : ht (torusPoint m y x s) = s := by
  rw [ht, torusPoint, toBand_val h]; ring

lemma toBand_germ {s : ℝ} (h : |s| < 100) :
    (fun r => (toBand r).val) =ᶠ[𝓝 s] fun r : ℝ => r/100 :=
  (continuous_abs.continuousAt.eventually (gt_mem_nhds h)).mono fun _ b => toBand_val b

lemma positive_toBand {s : ℝ} (h : |s| < 100) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      Manifold.Orientation.bandOrientation toBand s :=
  (Manifold.Orientation.positive_band_val.pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.positive_real (f := fun r => r/100) (by fun_prop)
      (by intro; norm_num)).pointwise _).germ (toBand_germ h).symm)

lemma smooth_toBand {s : ℝ} (h : |s| < 100) : SmoothAt R openBand toBand s :=
  LocalDiffeoAt.smoothAt (positive_toBand h).regular

lemma tangentMap_toBand {s : ℝ} (h : |s| < 100) (v : ℝ) : TangentMap R openBand toBand s v (v/100) :=
  by
    have a : TangentMap R openBand toBand s v (derivAt R openBand toBand s v) :=
      TangentMap.of (smooth_toBand h)
    have b : TangentMap R R (fun r : ℝ => (toBand r).val) s v (v/100) :=
      ((TangentMap.self (A := R) s v).div 100).germ (toBand_germ h).symm
    exact a.eq (a.scalar.uniq b)

def tangent (m : ℕ) [EvenSize m] (p : ThickenedPage.X) (y x s : ℝ) : ModelSpace ThickenedPage :=
  (((scaledTangent m p.1.1).symm y, (scaledTangent m p.1.2).symm x), s/100)

lemma tangentMap_torusPoint (m : ℕ) [EvenSize m] {k} {A : OpenManifold k}
    {p : A.X} {w : ModelSpace A} {y x s : A.X → ℝ} {dy dx ds}
    (a : TangentMap A R y p w dy) (b : TangentMap A R x p w dx) (c : TangentMap A R s p w ds)
    (h : |s p| < 100) :
    TangentMap A ThickenedPage (fun q => torusPoint m (y q) (x q) (s q)) p w
      (tangent m (torusPoint m (y p) (x p) (s p)) dy dx ds) :=
  ((a.outgoingResolution (tangentMap_angle m _ _)).pair (b.outgoingResolution
        (tangentMap_angle m _ _))).pair
    (c.outgoingResolution (tangentMap_toBand h _))

/-! Wind chart criterion. -/

abbrev chartOrientation :=
  Manifold.Orientation.rightFirst (Manifold.Collars.euclidean 2).orientation
    Manifold.Orientation.realOrientation

abbrev planeOrientation :=
  Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
    Manifold.Orientation.realOrientation

abbrev thickenedPageWind :=
  Manifold.Orientation.rightFirst (Manifold.Orientation.rightFirst
      Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation)
    Manifold.Orientation.bandOrientation

lemma pos_raw :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeCylinder.inside.orientation
      chartOrientation interiorCoords := by
  unfold Manifold.Collars.planeCylinder; rw [Manifold.Collars.cylinder_orientation]
  exact (Manifold.Collars.openDisk_pos 2).prod Manifold.Orientation.positive_band_val

lemma tor_dir (M : AnnularWords.Models) :
    M.torus.cylinder.inside.orientation = thickenedPageWind := by
  rw [Manifold.Collars.cylinder_orientation, M.torus_dir]

lemma standardTransition_negative :
    Manifold.Orientation.PreservesOrientation planeOrientation.neg planeOrientation Prod.swap :=
  (show Manifold.Orientation.PreservesOrientation planeOrientation planeOrientation.neg
      Prod.swap from Manifold.Orientation.positive_swap Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation).negL

private lemma unroll :
    Manifold.Orientation.PreservesOrientation chartOrientation (Manifold.Orientation.rightFirst
        (m := 1) (n := 2) Manifold.Orientation.realOrientation planeOrientation)
      (show PortCoordinates → ℝ × ℝ × ℝ from fun q => (heightCoord q, planarCoords q)) :=
  let l :=
    Manifold.Orientation.positive_axes.comp (Manifold.Orientation.positive_swap_head_tail
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
  (l.prod (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.realOrientation)).comp (Manifold.Orientation.positive_assoc
      Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation)

private lemma interpolateOddIndex :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.realOrientation.neg planeOrientation) (Manifold.Orientation.rightFirst
        (m := 2) (n := 1) planeOrientation Manifold.Orientation.realOrientation)
      (show ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ from fun q => ((q.2.1, q.1), q.2.2)) := by
  let E := Equiv.prodAssoc ℝ ℝ ℝ
  have a :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.realOrientation.neg planeOrientation)
      (Manifold.Orientation.rightFirst (m := 2) (n := 1) planeOrientation.neg Manifold.Orientation.realOrientation) E.symm := by
    have h :=
      (Manifold.Orientation.positive_assoc Manifold.Orientation.realOrientation.neg
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation).inverse
      E.symm_apply_apply E.surjective
    conv at h => arg 2; rw [Manifold.Orientation.rightFirst_neg_left]
    exact h
  exact a.comp (standardTransition_negative.prod (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.realOrientation))

lemma pos_chart (m : ℕ) [EvenSize m]
    {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ × ℝ × ℝ → ℝ} {q : PortCoordinates}
    (a : Manifold.Orientation.PreservesOrientation planeOrientation planeOrientation f)
    (b : ∀ p, Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation.neg (fun z => g (z, p)))
    (c : ∀ p, SmoothAt (R.prod (R.prod R)) R g p)
    (h : |(f (planarCoords q)).2| < 100) :
    Manifold.Orientation.PreservesOrientationAt chartOrientation thickenedPageWind (fun r =>
      torusPoint m (f (planarCoords r)).1 (g (heightCoord r,planarCoords r)) (f (planarCoords r)).2) q := by
  have skew :=
    Manifold.Orientation.positiveAt_skew_left (c (heightCoord q, planarCoords q))
      ((b _).pointwise _)
    (a.pointwise (planarCoords q))
  have top := ((unroll.pointwise q).comp skew).comp (interpolateOddIndex.pointwise _)
  exact top.comp ((((positive_angle m).prod (positive_angle m)).pointwise _).prod
      (positive_toBand h))

end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

variable (M : AnnularWords.Models)
variable {m : ℕ} (i : Fin m)

def signIndicator : ℝ := (1+alternatingSign i)/2

def liftS (u v : ℝ) := alternatingSign i * u / 2 - 2 * perturb u v

def slotChartS (q : PortCoordinates) := liftS i (axialCoord q) (widthCoord q)

def slotChartY (q : PortCoordinates) := axialCoord q - alternatingSign i * slotChartS i q

private def slotChartXr (e : ℝ) (q : PortCoordinates) :=
  transversePosition i + signIndicator i * e * bump (axialCoord q) - heightCoord q

def slotChartX (e : Offset) := slotChartXr i e.val

private def castSlotChart (e : ℝ) (q : PortCoordinates) :=
  torusPoint m (axialPosition i + slotChartY i q) (slotChartXr i e q) (slotChartS i q)

def slotChart (e : Offset) : PortCoordinates → ThickenedPage.X := castSlotChart i e.val

lemma slotChart_fst (e : Offset) (q) :
    (slotChart i e q).1 = (angle m (axialPosition i + slotChartY i q),
        angle m (slotChartX i e q)) := rfl

lemma slotChartX_eq (e q) :
    slotChartX i e q = transversePosition i + signIndicator i * e.val * bump (axialCoord q) -
      heightCoord q := rfl

section
variable {q : PortCoordinates}

lemma slotChartS_bound (h : InBox q) : |slotChartS i q| < 6 := by
  apply (abs_sub _ _).trans_lt
  rw [abs_div, abs_mul, abs_n, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith [perturb_bound (axialCoord q) (widthCoord q), h.u, h.v]

lemma slotChartY_bound (h : InBox q) : |slotChartY i q| < 10 := by
  apply (abs_sub _ _).trans_lt
  rw [abs_mul, abs_n]
  linarith [slotChartS_bound i h, h.u]

lemma signIndicator_bound : |signIndicator i| ≤ 1 := by
  rw [signIndicator, alternatingSign]; split <;> norm_num

lemma slotChartX_bound (e : Offset) (h : InBox q) : |slotChartX i e q - transversePosition i| < 3 := by
  rw [slotChartX_eq, add_sub_assoc, add_sub_cancel_left]
  apply (abs_sub _ _).trans_lt
  rw [abs_mul, abs_mul, abs_of_nonneg (Crossing.bump_nonneg _)]
  have r : |signIndicator i| * |e.val| * bump (axialCoord q) ≤ 1 :=
    (mul_le_of_le_one_left (Crossing.bump_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (signIndicator_bound _)).trans (e.prop.trans (by norm_num)))).trans (Crossing.bump_le_one _)
  linarith [h.z]

lemma slotChartS_safe (h : InBox q) : |slotChartS i q| < 100 :=
  (slotChartS_bound i h).trans (by norm_num)

lemma ht_slotChart (e : Offset) (h : InBox q) : ht (slotChart i e q) = slotChartS i q :=
  ht_toBand _ _ _ (slotChartS_safe i h)

end

lemma liftS_neg (u) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation.neg (liftS i u) :=
  (positive_perturb u).comp (Manifold.Orientation.negative_real (f := fun w => alternatingSign i *
        u / 2 - 2*w)
    (by fun_prop) (by intro; norm_num [deriv_const_mul_field]))

lemma liftS_inj (u) : Injective (liftS i u) := by
  intro v t e
  unfold liftS at e
  exact (perturb_strict u).injective (by linarith)

lemma smooth_num {k} {A : OpenManifold k} {p : A.X} (c : ℝ) :
    SmoothAt A R (fun _ => c) p := smoothAt_const _

lemma liftS_smooth {k : ℕ} {A : OpenManifold k} {u v : A.X → ℝ} {p}
    (a : SmoothAt A R u p) (b : SmoothAt A R v p) :
    SmoothAt A R (fun q => liftS i (u q) (v q)) p := by
  simp only [liftS, div_eq_mul_inv]
  exact (((smooth_num _).mul a).mul (smooth_num _)).sub
    ((smooth_num _).mul (perturb_comp_smoothAt a b))

lemma slotChartS_smooth (q) : SmoothAt PortSpace R (slotChartS i) q :=
  liftS_smooth i (axialCoord_smooth q) (widthCoord_smooth q)

lemma slotChartY_smooth (q) : SmoothAt PortSpace R (slotChartY i) q :=
  (axialCoord_smooth q).sub ((smooth_num _).mul (slotChartS_smooth i q))

private lemma base_positive :
    Manifold.Orientation.PreservesOrientation planeOrientation planeOrientation
      (fun p => (axialPosition i + (p.2 - alternatingSign i * liftS i p.2 p.1),
            liftS i p.2 p.1)) := by
  have a :
      Manifold.Orientation.PreservesOrientation planeOrientation
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation.neg
          Manifold.Orientation.realOrientation)
      (fun p : ℝ × ℝ => (liftS i p.2 p.1, p.2)) :=
    Manifold.Orientation.positive_of fun ⟨v, u⟩ =>
      Manifold.Orientation.positiveAt_skew_left (liftS_smooth i smoothAt_snd smoothAt_fst) ((liftS_neg i u).pointwise v)
        ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation).pointwise u)
  rw [Manifold.Orientation.rightFirst_neg_left] at a
  let l (p : ℝ × ℝ) := axialPosition i + (p.1 - alternatingSign i * p.2)
  have ls (p) : SmoothAt (R.prod R) R l p :=
    (smooth_num _).add (smoothAt_fst.sub ((smooth_num _).mul smoothAt_snd))
  have b :
      Manifold.Orientation.PreservesOrientation planeOrientation planeOrientation
        (fun p : ℝ × ℝ => (l p, p.2)) :=
    Manifold.Orientation.positive_of fun ⟨u, s⟩ =>
      Manifold.Orientation.positiveAt_skew_left (ls (u, s))
        ((Manifold.Orientation.positive_real (f := fun w => l (w, s)) (by unfold l; fun_prop)
          (by intro; simp [l])).pointwise u) ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation).pointwise s)
  exact (a.comp standardTransition_negative).comp b

variable [EvenSize m]

lemma positive_slotChart (e : Offset) {q} (h : InBox q) :
    Manifold.Orientation.PreservesOrientationAt chartOrientation thickenedPageWind
      (slotChart i e) q :=
  pos_chart m (base_positive i)
    (g := fun p => transversePosition i + signIndicator i * e.val * bump p.2.2 - p.1)
    (fun _ => Manifold.Orientation.negative_real (by dsimp only; fun_prop) (by intro; simp))
    (fun p => ((smooth_num _).add ((smooth_num _).mul
      ((CrossingBounds.bump_smooth p.2.2).comp (A := R.prod (R.prod R)) (x := p) (f := fun q => q.2.2) smoothAt_snd.snd))).sub smoothAt_fst)
    (slotChartS_safe i h)

lemma slotChart_inj (e) {p q} (hp : InBox p) (hq : InBox q)
    (h : slotChart i e p = slotChart i e q) : p = q := by
  have s := congrArg ht h
  rw [ht_slotChart _ _ hp, ht_slotChart _ _ hq] at s
  have g := congrArg Prod.fst h
  rw [slotChart_fst, slotChart_fst, Prod.mk.injEq] at g
  have y := angle_inj_small _ g.1 (by
    rw [abs_lt]; constructor <;> linarith [abs_lt.mp (slotChartY_bound i hp), abs_lt.mp (slotChartY_bound i hq)])
  have x := angle_inj_small _ g.2 (by
    rw [abs_lt]; constructor <;> linarith [abs_lt.mp (slotChartX_bound i e hp), abs_lt.mp (slotChartX_bound i e hq)])
  rw [slotChartY, slotChartY, s, add_right_inj, sub_left_inj] at y
  rw [slotChartX_eq, slotChartX_eq, y, sub_right_inj] at x
  rw [slotChartS, slotChartS, y] at s
  exact cadence_ext y (liftS_inj i _ s) x

lemma slotChart_separate {j : Fin m} {e f} {p q} (hp : InBox p) (hq : InBox q)
    (h : slotChart i e p = slotChart j f q) : i = j := by
  by_contra ne
  have g := congrArg Prod.fst h
  rw [slotChart_fst, slotChart_fst, Prod.mk.injEq] at g
  have a := offset_away ne (slotChartY_bound j hq)
  rw [← g.1, offset_here i (slotChartY_bound i hp)] at a
  linarith [slotChartY_bound i hp]

lemma here_slotChart (e) {q} (h : InBox q) :
    LocalDiffeoAt PortSpace ThickenedPage (slotChart i e) q :=
  (positive_slotChart i e h).regular

section
variable {k l d : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold d}
  {f : A.X → B.X} {g : B.X → C.X} {x : A.X}

lemma smoothAt_comp (h : SmoothAt A B f x) (l : SmoothAt B C g (f x)) :
    SmoothAt A C (g ∘ f) x := l.comp h

lemma smoothOn_comp {s} (h : SmoothGermWithin A B f s x) (l : SmoothAt B C g (f x)) (hx : x ∈ s) :
    SmoothGermWithin A C (g ∘ f) s x :=
  l.smoothGermWithin.comp (t := univ) h hx (.of_forall fun _ => trivial)

end

private lemma cast_smooth (e : ℝ) {q} (h : InBox q) :
    SmoothAt (R.prod PortSpace) ThickenedPage (uncurry (castSlotChart i)) (e, q) := by
  have r : SmoothAt (R.prod PortSpace) PortSpace Prod.snd (e, q) := smoothAt_snd
  have y := (smooth_num (axialPosition i)).add (smoothAt_comp r (slotChartY_smooth i q))
  have x : SmoothAt (R.prod PortSpace) R (uncurry (slotChartXr i)) (e, q) :=
    ((smooth_num _).add (((smooth_num _).mul smoothAt_fst).mul
      (smoothAt_comp r (axialCoord_smooth q) |>.post bump Crossing.bump_smooth R.atlas.dim))).sub
      (smoothAt_comp r (heightCoord_smooth q))
  have s := smoothAt_comp r (slotChartS_smooth i q)
  exact ((smoothAt_comp y (here_angle m _).smoothAt).pair (smoothAt_comp x
        (here_angle m _).smoothAt)).pair
    (smoothAt_comp s (smooth_toBand (slotChartS_safe i h)))

def torusSlot (e : Offset) : Embedding Manifold.Collars.planeCylinder M.torus.cylinder where
  f := slotChart i e ∘ interiorCoords
  preservesOrientation := by
    rw [tor_dir]
    exact Manifold.Orientation.positive_of fun z => (pos_raw.pointwise z).comp
      (positive_slotChart _ _ (inBox (interiorCoords_mem z)))
  inj := fun p q h => interiorCoords_inj
    (slotChart_inj i e (inBox (interiorCoords_mem p)) (inBox (interiorCoords_mem q)) h)

lemma mounted_slotChart {k : ℕ} {A : OpenManifold k} {s : Set A.X} {e : A.X → Offset}
    (he : ∀ x ∈ s, SmoothGermWithin A R (fun y => (e y).val) s x) :
    EmbedsCylinder A s (M := M.torus.cylinder) (fun x => slotChart i (e x)) where
  inj _ _ := fun _ hp _ hq h => slotChart_inj _ _ (inBox hp) (inBox hq) h
  pos x _ := (torusSlot M i (e x)).preservesOrientation
  fiber x hx q hq := by
    change FiberwiseDiffeoAt A PortSpace ThickenedPage _ _ _
    refine ⟨hx, ?_, here_slotChart i (e x) (inBox hq)⟩
    have h : SmoothGermWithin (A.prod PortSpace) (R.prod PortSpace)
        (fun y => ((e y.1).val, y.2)) (Prod.fst ⁻¹' s) (x, q) :=
      ((he x hx).comp (A := A.prod PortSpace) (x := (x, q)) (f := Prod.fst)
        smoothAt_fst.smoothGermWithin hx self_mem_nhdsWithin).pair smoothAt_snd.smoothGermWithin
    exact smoothOn_comp h (cast_smooth i _ (inBox hq)) hx

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
