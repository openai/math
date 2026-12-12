import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Geometry.Manifold.Gluing.Rounding
import OAI.Geometry.Skein.CupCap.CutoffProfiles

/-!
Radial smoothing gives collar coordinates for rounding a corner at a seam.
-/

/-! ## The arch through a round corner -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision.SeamIsotopy.Radial
open Manifold.Gluing Manifold.Gluing.Rounding
open Skein.CupCap LittleDisks
open Function Set Filter _root_.Topology Real
open scoped ContDiff

def squaredRadius (x : ℝ) := widen x ^ 2

lemma squaredRadius_nonneg (x) : 0 ≤ squaredRadius x := sq_nonneg _

lemma squaredRadius_zero : squaredRadius 0 = 0 := by simp [squaredRadius, widen]

lemma squaredRadius_neg (x) : squaredRadius (-x) = squaredRadius x := by simp [squaredRadius, widen]

lemma squaredRadius_abs (x) : squaredRadius |x| = squaredRadius x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, squaredRadius_neg]

lemma squaredRadius_increasing : StrictMonoOn squaredRadius Half :=
  fun x hx y hy h =>
  pow_lt_pow_left₀
    (strictMonoOn_widen (Band.pos ⟨x, hx⟩).2 (Band.pos ⟨y, hy⟩).2 h)
    (widen_nonneg ⟨x, hx⟩)
    (by decide)

lemma squaredRadius_smooth (x) (hx : x ∈ Manifold.Gluing.Band) : ContDiffAt ℝ ∞ squaredRadius x :=
  (widen_smooth x hx).pow _

lemma deriv_squaredRadius_ne_zero (x) (hx : x ∈ Manifold.Gluing.Band) (h : 0 < squaredRadius x) :
    deriv squaredRadius x ≠ 0 := by
  have e : compress ∘ widen =ᶠ[𝓝 x] id :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ hy => compress_widen _ hy
  have w := ((widen_smooth x hx).differentiableAt (by simp)).hasDerivAt
  have g := (compress_smooth.differentiable (by simp) (widen x)).hasDerivAt
  have p : deriv compress (widen x) * deriv widen x = 1 :=
    (g.comp x w).deriv.symm.trans (e.deriv_eq.trans (deriv_id _))
  have j : widen x ≠ 0 := by
    rintro eq
    rw [squaredRadius, eq, zero_pow (by decide)] at h
    exact lt_irrefl _ h
  have q : deriv widen x ≠ 0 :=
    (mul_ne_zero_iff.mp (p.symm ▸ one_ne_zero)).2
  apply (w.pow 2).deriv.trans_ne
  simp [j, q]

structure Profile where
  transition : SmoothCutoff
  width : Homothety ℝ
  pos : 0 < width.lo
  small : width.hi < 1

namespace Profile

variable (p : Profile)

/-- Scalar +1 inside arch, -1 outside. -/
def heightProfile (v : ℝ) := -(p.transition.interval p.width (compress √v))

def low := squaredRadius p.width.lo

def high := squaredRadius p.width.hi

lemma lo_half : p.width.lo ∈ Half := ⟨p.pos.le, p.width.lo_lt_hi.trans p.small⟩

lemma hi_half : p.width.hi ∈ Half := ⟨(p.pos.trans p.width.lo_lt_hi).le, p.small⟩

lemma low_pos : 0 < p.low :=
  squaredRadius_zero ▸ squaredRadius_increasing (0 : Half).2 p.lo_half p.pos

lemma low_lt_high : p.low < p.high :=
  squaredRadius_increasing p.lo_half p.hi_half p.width.lo_lt_hi

lemma heightProfile_anti : Antitone p.heightProfile := by
  have hg : Monotone compress := fun _ _ h =>
    div_le_div_of_nonneg_right (arctan_mono h) (by positivity)
  exact fun _ _ h => neg_le_neg (p.transition.interval_mono p.width (hg (sqrt_le_sqrt h)))

lemma heightProfile_squaredRadius {x} (hx : x ∈ Half) :
    p.heightProfile (squaredRadius x) = -(p.transition.interval p.width x) := by
  rw [heightProfile, squaredRadius, sqrt_sq (show 0 ≤ widen x from widen_nonneg ⟨x, hx⟩),
      compress_widen x (Band.pos ⟨x, hx⟩).2]

lemma heightProfile_mem (v) : p.heightProfile v ∈ Icc (-1) 1 :=
  let h := (p.transition.interval_regularProfile p.width).mem (compress √v)
  ⟨neg_le_neg h.2, neg_le.mpr h.1⟩

lemma heightProfile_eq_neg_one {v} (h : p.high ≤ v) : p.heightProfile v = -1 :=
  le_antisymm
    ((p.heightProfile_anti h).trans_eq
        (by rw [high, p.heightProfile_squaredRadius p.hi_half, p.transition.interval_high le_rfl]))
    (p.heightProfile_mem _).1

lemma heightProfile_eq_one {v} (h : v ≤ p.low) : p.heightProfile v = 1 :=
  le_antisymm (p.heightProfile_mem _).2
    ((p.heightProfile_anti h).trans'
        (by rw [low, p.heightProfile_squaredRadius p.lo_half, p.transition.interval_low le_rfl, neg_neg]))

lemma heightProfile_smooth : ContDiff ℝ ∞ p.heightProfile := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  rcases lt_or_ge v p.low with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((eventually_le_nhds h).mono fun _ hu => p.heightProfile_eq_one hu)
  have hv := p.low_pos.trans_le h
  exact ((p.transition.interval_regularProfile p.width).smooth.contDiffAt.comp _ <|
    compress_smooth.contDiffAt.comp _ <| contDiffAt_id.sqrt hv.ne').neg

lemma deriv_heightProfile_ne_zero {v} (h : p.heightProfile v ∈ Ioo (-1) 1) :
    deriv p.heightProfile v ≠ 0 := by
  have h0 : p.low < v :=
    lt_of_not_ge fun k => h.2.ne (p.heightProfile_eq_one k)
  have hv := p.low_pos.trans h0
  unfold heightProfile
  have g := (hasDerivAt_arctan (√v)).div_const (π/2)
  have d :=
    (p.transition.interval_regularProfile p.width).smooth.differentiable (by simp) (compress √v)
  apply ne_of_eq_of_ne
    (d.hasDerivAt.comp v
      ((show HasDerivAt compress _ (√v) from g).comp v (hasDerivAt_sqrt hv.ne'))).neg.deriv
  have hp : p.transition.interval p.width (compress √v) ∈ Ioo (-1) 1 :=
    ⟨neg_lt.mp h.2, lt_of_neg_lt_neg h.1⟩
  exact neg_ne_zero.mpr <| mul_ne_zero ((p.transition.interval_deriv hp).ne') (by positivity)

def smoothingScale := p.low/20

lemma smoothingScale_pos : 0 < p.smoothingScale := div_pos p.low_pos (by norm_num)

lemma smoothingScale_small : 2*p.smoothingScale < p.low := by
  unfold smoothingScale
  linarith only [p.low_pos]

def smoothRadius (soft : Bool) (v : ℝ) :=
  if soft then v * smoothTransition (2*v/p.smoothingScale - 1)
  else v

variable (soft : Bool)

lemma smoothRadius_zero : p.smoothRadius soft 0 = 0 := by cases soft <;> simp [smoothRadius]

lemma smoothRadius_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ p.smoothRadius soft v := by
  cases soft
  · exact hv
  · exact mul_nonneg hv (smoothTransition.nonneg _)

lemma smoothRadius_le {v : ℝ} (hv : 0 ≤ v) : p.smoothRadius soft v ≤ v := by
  cases soft
  · exact le_rfl
  · exact mul_le_of_le_one_right hv (smoothTransition.le_one _)

lemma smoothRadius_eq_self {v : ℝ} (hv : p.smoothingScale ≤ v) : p.smoothRadius soft v = v := by
  cases soft
  · rfl
  · have ht : 2 ≤ 2*v/p.smoothingScale := by rw [le_div_iff₀ p.smoothingScale_pos]; linarith
    simp [smoothRadius, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*v/p.smoothingScale - 1)]

lemma smoothRadius_eq_zero {v : ℝ} (hv : v ≤ p.smoothingScale/2) : p.smoothRadius true v = 0 := by
  have ht : 2*v/p.smoothingScale ≤ 1 := by rw [div_le_iff₀ p.smoothingScale_pos]; linarith
  simp [smoothRadius, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]

lemma smoothRadius_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    p.smoothRadius soft x ≤ p.smoothRadius soft y := by
  cases soft
  · exact h
  · have hh : 2*x/p.smoothingScale ≤ 2*y/p.smoothingScale :=
      div_le_div_of_nonneg_right (by linarith) p.smoothingScale_pos.le
    exact mul_le_mul h (smoothTransition.monotone (by linarith))
      (smoothTransition.nonneg _) (hx.trans h)

lemma smoothRadius_smooth : ContDiff ℝ ∞ (p.smoothRadius soft) := by
  cases soft
  · exact contDiff_id
  · exact contDiff_id.mul (smoothTransition.contDiff.comp <|
      (((contDiff_const.mul contDiff_id).div_const p.smoothingScale).sub contDiff_const))

def horizontal (x : ℝ) := p.smoothRadius soft (squaredRadius x)

def vertical (y : ℝ) := p.horizontal true (max 0 y)

lemma horizontal_nonneg (x) : 0 ≤ p.horizontal soft x :=
  p.smoothRadius_nonneg soft (squaredRadius_nonneg x)

lemma vertical_nonneg (y) : 0 ≤ p.vertical y := p.horizontal_nonneg true _

lemma horizontal_zero : p.horizontal soft 0 = 0 := by
  rw [horizontal, squaredRadius_zero, p.smoothRadius_zero]

lemma vertical_zero : p.vertical 0 = 0 := by rw [vertical, max_self, p.horizontal_zero]

lemma horizontal_neg (x) : p.horizontal soft (-x) = p.horizontal soft x := by
  rw [horizontal, squaredRadius_neg]; rfl

lemma horizontal_abs (x) : p.horizontal soft |x| = p.horizontal soft x := by rw [horizontal,squaredRadius_abs]; rfl

lemma vertical_eq {y} (hy : 0 ≤ y) : p.vertical y = p.horizontal true y := by
  rw [vertical, max_eq_right hy]

lemma horizontal_locally_zero : p.horizontal true =ᶠ[𝓝 0] fun _ => 0 := by
  have e : ContinuousAt squaredRadius 0 :=
    (squaredRadius_smooth 0 (0 : Manifold.Gluing.Band).2).continuousAt
  have h0 : squaredRadius 0 < p.smoothingScale/2 :=
    squaredRadius_zero.symm ▸ half_pos p.smoothingScale_pos
  exact (e.eventually (eventually_le_nhds h0)).mono fun _ h => p.smoothRadius_eq_zero h

lemma vertical_locally_zero {y} (hy : y ≤ 0) : p.vertical =ᶠ[𝓝 y] fun _ => 0 := by
  have h := p.horizontal_locally_zero
  rw [← max_eq_left hy] at h
  have e : ContinuousAt (fun y => max 0 y) y := continuousAt_const.max continuousAt_id
  have k := e.eventually h
  exact k.mono fun _ h => h.trans (max_eq_left hy)

lemma horizontal_smooth {x} (hx : |x| < 1) : ContDiffAt ℝ ∞ (p.horizontal soft) x :=
  (p.smoothRadius_smooth soft).contDiffAt.comp _ (squaredRadius_smooth _ (abs_lt.mp hx))

lemma vertical_smooth {y} (hy : y < 1) : ContDiffAt ℝ ∞ p.vertical y := by
  rcases le_or_gt y 0 with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (p.vertical_locally_zero h)
  exact (p.horizontal_smooth true (abs_lt.mpr ⟨by linarith, hy⟩)).congr_of_eventuallyEq
    ((eventually_ge_nhds h).mono fun _ h => p.vertical_eq h)

lemma horizontal_mono : MonotoneOn (p.horizontal soft) Half :=
  fun _ hx _ hy h =>
    p.smoothRadius_mono soft (squaredRadius_nonneg _) (squaredRadius_increasing.monotoneOn hx hy h)

lemma vertical_mono : MonotoneOn p.vertical (Iio 1) :=
  fun _ hx _ hy h =>
    p.horizontal_mono true ⟨le_max_left .., max_lt zero_lt_one hx⟩
      ⟨le_max_left .., max_lt zero_lt_one hy⟩ (max_le_max le_rfl h)

lemma high_le_horizontal {x} (hx : |x| < 1) (h : p.width.hi ≤ |x|) :
    p.high ≤ p.horizontal soft x := by
  rw [← p.horizontal_abs]
  have hhi : p.smoothingScale ≤ squaredRadius p.width.hi :=
    (by linarith [p.smoothingScale_small, p.smoothingScale_pos] : p.smoothingScale ≤ p.low).trans p.low_lt_high.le
  exact le_trans (p.smoothRadius_eq_self soft hhi).ge
    (p.horizontal_mono soft p.hi_half ⟨abs_nonneg _, hx⟩ h)

lemma high_le_vertical {y} (hy : y < 1) (h : p.width.hi ≤ y) : p.high ≤ p.vertical y := by
  have hy0 := p.hi_half.1.trans h
  rw [p.vertical_eq hy0]
  exact p.high_le_horizontal true (by rw [abs_of_nonneg hy0]; exact hy)
    (by rw [abs_of_nonneg hy0]; exact h)

lemma heightProfile_horizontal {x} (hx : x ∈ Half) :
    p.heightProfile (p.horizontal soft x) = -(p.transition.interval p.width x) := by
  rw [← p.heightProfile_squaredRadius hx, horizontal]
  rcases le_or_gt p.smoothingScale (squaredRadius x) with h|h
  · rw [p.smoothRadius_eq_self soft h]
  have hx : squaredRadius x ≤ p.low := by linarith only [h,p.smoothingScale_pos,p.smoothingScale_small]
  rw [p.heightProfile_eq_one ((p.smoothRadius_le soft (squaredRadius_nonneg _)).trans hx),
      p.heightProfile_eq_one hx]

lemma horizontal_deriv {x} (hx : |x| < 1) (h : p.smoothingScale < p.horizontal soft x) :
    deriv (p.horizontal soft) x ≠ 0 := by
  have ht := h.trans_le (p.smoothRadius_le soft (squaredRadius_nonneg x))
  have e : p.horizontal soft =ᶠ[𝓝 x] squaredRadius :=
    ((squaredRadius_smooth x (abs_lt.mp hx)).continuousAt.eventually
      (eventually_ge_nhds ht)).mono fun _ h => p.smoothRadius_eq_self soft h
  rw [e.deriv_eq]
  exact deriv_squaredRadius_ne_zero x (abs_lt.mp hx) (p.smoothingScale_pos.trans ht)

lemma vertical_deriv {y} (hy : y < 1) (h : p.smoothingScale < p.vertical y) :
    deriv p.vertical y ≠ 0 := by
  have h0 : 0 < y := by
    by_contra! hh
    rw [(p.vertical_locally_zero hh).eq_of_nhds] at h
    exact lt_asymm h p.smoothingScale_pos
  have e : p.vertical =ᶠ[𝓝 y] p.horizontal true :=
    (eventually_ge_nhds h0).mono fun _ h => p.vertical_eq h
  rw [e.deriv_eq]
  exact p.horizontal_deriv true (by rw [abs_of_pos h0]; exact hy)
    (by rw [← e.eq_of_nhds]; exact h)

def roundedHeight (z : ℝ × ℝ) :=
  if |z.1| < 1 ∧ z.2 < 1 then p.heightProfile (p.horizontal soft z.1 + p.vertical z.2) else -1

lemma roundedHeight_neg (x y) : p.roundedHeight soft (-x, y) = p.roundedHeight soft (x, y) := by
  simp only [roundedHeight, abs_neg, p.horizontal_neg]

lemma roundedHeight_inside {x y} (hx : |x| < 1) (hy : y < 1) :
    p.roundedHeight soft (x, y) = p.heightProfile (p.horizontal soft x + p.vertical y) :=
      ite_eq_left ⟨hx, hy⟩

lemma roundedHeight_mem (z) : p.roundedHeight soft z ∈ Icc (-1) 1 := by
  unfold roundedHeight
  split
  · exact p.heightProfile_mem _
  exact ⟨le_rfl, by norm_num⟩

lemma roundedHeight_out {z : ℝ × ℝ} (h : p.width.hi ≤ |z.1| ∨ p.width.hi ≤ z.2) :
    p.roundedHeight soft z = -1 := by
  unfold roundedHeight
  split
  · rename_i hz
    apply p.heightProfile_eq_neg_one
    rcases h with h|h
    · exact (p.high_le_horizontal soft hz.1 h).trans (le_add_of_nonneg_right (p.vertical_nonneg _))
    exact (p.high_le_vertical hz.2 h).trans (le_add_of_nonneg_left (p.horizontal_nonneg soft _))
  · rfl

lemma roundedHeight_anti (x) : Antitone (fun y => p.roundedHeight soft (x, y)) := by
  intro y z h
  dsimp only
  by_cases hz : |x| < 1 ∧ z < 1
  · rw [p.roundedHeight_inside soft hz.1 hz.2, p.roundedHeight_inside soft hz.1 (h.trans_lt hz.2)]
    exact p.heightProfile_anti (by gcongr; exact p.vertical_mono (h.trans_lt hz.2) hz.2 h)
  rw [roundedHeight, ite_eq_right hz]
  exact (p.roundedHeight_mem soft _).1

lemma roundedHeight_germ {z : ℝ × ℝ} (hx : |z.1| < 1) (hy : z.2 < 1) :
    p.roundedHeight soft =ᶠ[𝓝 z] fun u => p.heightProfile (p.horizontal soft u.1 +
        p.vertical u.2) := by
  filter_upwards [continuousAt_fst.abs.eventually (eventually_lt_nhds hx),
    continuousAt_snd.eventually (eventually_lt_nhds hy)] with ⟨s, t⟩ hs ht
  exact p.roundedHeight_inside soft hs ht

lemma roundedHeight_smooth : ContDiff ℝ ∞ (p.roundedHeight soft) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases lt_or_ge |z.1| 1 with hx|hx
  · rcases lt_or_ge z.2 1 with hy|hy
    · exact (p.heightProfile_smooth.contDiffAt.comp _
        (((p.horizontal_smooth soft hx).comp _ contDiffAt_fst).add
          ((p.vertical_smooth hy).comp _ contDiffAt_snd))).congr_of_eventuallyEq
          (p.roundedHeight_germ soft hx hy)
    exact contDiffAt_const.congr_of_eventuallyEq
      ((continuousAt_snd.eventually (eventually_ge_nhds (p.small.trans_le hy))).mono
        fun _ h => p.roundedHeight_out soft (.inr h))
  exact contDiffAt_const.congr_of_eventuallyEq
      ((continuousAt_fst.abs.eventually (eventually_ge_nhds (p.small.trans_le hx))).mono
        fun _ h => p.roundedHeight_out soft (.inl h))

lemma roundedHeight_bottom {x : ℝ} (hx : 0 ≤ x) :
    p.roundedHeight soft (x, 0) = -(p.transition.interval p.width x) := by
  rcases lt_or_ge x 1 with h|h
  · rw [p.roundedHeight_inside soft (by rwa [abs_of_nonneg hx]) zero_lt_one, p.vertical_zero,
      add_zero, p.heightProfile_horizontal soft ⟨hx, h⟩]
  have hx' := p.small.le.trans h
  rw [p.transition.interval_high hx', p.roundedHeight_out soft
      (.inl (by simpa only [abs_of_nonneg hx] using hx'))]

lemma roundedHeight_bottom_collar :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y, y ≤ c → p.roundedHeight soft (x, y) = p.roundedHeight soft
      (x, 0) := by
  obtain ⟨c, ch, ch'⟩ : ∃ c : ℝ, p.vertical c = 0 ∧ c ∈ Ioo 0 1 :=
    (mem_closure_iff_nhds.mp
      (show (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) by rw [closure_Ioo zero_ne_one]; norm_num)
      _ (p.vertical_locally_zero le_rfl))
  refine ⟨c, ch'.1, ch'.2, fun x y h => ?_⟩
  have hy := h.trans_lt ch'.2
  have v : p.vertical y = 0 :=
    le_antisymm ((p.vertical_mono hy ch'.2 h).trans_eq ch) (p.vertical_nonneg _)
  simp only [roundedHeight, v, p.vertical_zero, hy, zero_lt_one]

lemma roundedHeight_center_collar :
    ∀ᶠ x in 𝓝 (0 : ℝ), ∀ y, p.roundedHeight true (x, y) = p.roundedHeight true (0, y) := by
  filter_upwards [continuousAt_id.abs.eventually
    (eventually_lt_nhds (by norm_num : |id (0:ℝ)| < 1)),p.horizontal_locally_zero] with x h hx y
  change |x| < _ at h
  simp only [roundedHeight, h, hx, p.horizontal_zero, abs_zero, zero_lt_one]

private lemma curve_sub {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {x}
    (hf : DifferentiableAt ℝ f (γ x))
    (hγ : DifferentiableAt ℝ γ x)
    (h : deriv (f ∘ γ) x ≠ 0) : fderiv ℝ f (γ x) ≠ 0 := by
  rw [deriv, fderiv_comp x hf hγ] at h
  intro e
  rw [e] at h
  exact h rfl

lemma roundedHeight_sub {z} (h : p.roundedHeight soft z ∈ Ioo (-1) 1) :
    fderiv ℝ (p.roundedHeight soft) z ≠ 0 := by
  rcases z with ⟨x, y⟩
  have hxy : |x| < 1 ∧ y < 1 := by
    by_contra k
    exact h.1.ne' (ite_eq_right k)
  rw [p.roundedHeight_inside soft hxy.1 hxy.2] at h
  have ht : p.low < p.horizontal soft x + p.vertical y :=
    lt_of_not_ge fun he => h.2.ne (p.heightProfile_eq_one he)
  have hg :=
    (p.heightProfile_smooth.differentiable (by simp) (p.horizontal soft x +
          p.vertical y)).hasDerivAt
  have hd := p.deriv_heightProfile_ne_zero h
  have e := p.roundedHeight_germ soft (z := (x, y)) hxy.1 hxy.2
  rcases lt_or_ge p.smoothingScale (p.horizontal soft x) with hx | hx
  · have hc : DifferentiableAt ℝ (fun t => (t,y)) x := by fun_prop
    apply curve_sub (p.roundedHeight_smooth soft |>.differentiable (by simp) _) hc
    have he : (p.roundedHeight soft ∘ (fun t => (t, y))) =ᶠ[𝓝 x]
        p.heightProfile ∘ (fun t => p.horizontal soft t + p.vertical y) :=
      hc.continuousAt.eventually e
    rw [he.deriv_eq, (hg.comp x
      (((p.horizontal_smooth soft hxy.1).differentiableAt (by simp)).hasDerivAt.add_const _)).deriv]
    exact mul_ne_zero hd (p.horizontal_deriv soft hxy.1 hx)
  have hy : p.smoothingScale < p.vertical y := by linarith only [hx,ht,p.smoothingScale_small]
  have hc : DifferentiableAt ℝ (fun t => (x,t)) y := by fun_prop
  apply curve_sub (p.roundedHeight_smooth soft |>.differentiable (by simp) _) hc
  have he : (p.roundedHeight soft ∘ (fun t => (x, t))) =ᶠ[𝓝 y]
      p.heightProfile ∘ (fun t => p.horizontal soft x + p.vertical t) :=
    hc.continuousAt.eventually e
  rw [he.deriv_eq, (hg.comp y
    (((p.vertical_smooth hxy.2).differentiableAt (by simp)).hasDerivAt.const_add _)).deriv]
  exact mul_ne_zero hd (p.vertical_deriv hxy.2 hy)

/-- On the cylinder time convention. -/
def cup (d : ℝ) (z : ℝ × ℝ) := p.roundedHeight soft (z.1, d*(1-z.2)/2)

lemma cup_smooth (d : ℝ) : ContDiff ℝ ∞ (p.cup soft d) :=
  (p.roundedHeight_smooth soft).comp (by fun_prop)

lemma cup_back (d : ℝ) (hd : d ≠ 0) (x y : ℝ) :
    p.cup soft d (x, 1-2*y/d) = p.roundedHeight soft (x, y) := by
  have e : d*(1-(1-2*y/d))/2 = y := by field_simp; ring
  change p.roundedHeight soft (x, d*(1-(1-2*y/d))/2) = _
  rw [e]

lemma cup_sub {d : ℝ} (hd : d ≠ 0) (z : ℝ × ℝ)
    (h : p.cup soft d z ∈ Ioo (-1) 1) : fderiv ℝ (p.cup soft d) z ≠ 0 := by
  let y := (z.1, d*(1-z.2)/2)
  let f (z : ℝ × ℝ) := (z.1, 1-2*z.2/d)
  have e : f y = z := by
    apply Prod.ext
    · rfl
    · change 1-2*(d*(1-z.2)/2)/d = z.2
      field_simp
      ring
  have E : p.cup soft d ∘ f = p.roundedHeight soft :=
    funext fun z => p.cup_back soft d hd z.1 z.2
  intro hz
  apply p.roundedHeight_sub soft (z := y) h
  rw [← E, fderiv_comp y ((p.cup_smooth soft d).differentiable (by simp) _)
    (by unfold f; fun_prop),e,hz]
  rfl

lemma cup_initial {d : ℝ} (h : p.width.hi ≤ d) (x) :
    p.cup soft d (x, -1) = -1 :=
  p.roundedHeight_out soft (.inr (by dsimp; linarith))

lemma cup_final (d : ℝ) {g : Homothety ℝ}
    (hc : g.c = -p.width.c) (hr : g.r = p.width.r) (x) :
    p.cup soft d (x, 1) = p.transition.doubleProfile g p.width x := by
  change p.roundedHeight soft (x, d*(1-1)/2) = _
  rw [sub_self, mul_zero, zero_div]
  rcases le_total 0 x with hx | hx
  · have hi : g.hi ≤ x := by
      rw [Homothety.hi_eq, hc, hr]
      have := p.pos
      rw [Homothety.lo_eq] at this
      linarith
    rw [p.roundedHeight_bottom soft hx, p.transition.doubleProfile_right hi]
  rw [p.transition.doubleProfile_left (hx.trans p.pos.le), ← p.roundedHeight_neg,
      p.roundedHeight_bottom soft (neg_nonneg.mpr hx)]
  have e : g⁻¹.f x = -p.width⁻¹.f (-x) := by
    rw [Homothety.inv_f, Homothety.inv_f, hc, hr, smul_eq_mul, smul_eq_mul]
    ring
  rw [SmoothCutoff.interval, SmoothCutoff.interval, e, p.transition.neg]

lemma cup_flow {d : ℝ} (hd : p.width.hi < d) : Flow (p.cup soft d) := by
  have dpos := p.pos.trans (p.width.lo_lt_hi.trans hd)
  refine ⟨p.cup_smooth soft d, fun _ => p.roundedHeight_mem soft _, p.cup_sub soft dpos.ne',
    fun x y z h => p.roundedHeight_anti soft x (show d*(1-z)/2 ≤ d*(1-y)/2 from by gcongr),
    ?_⟩
  obtain ⟨c, hc, _, h⟩ := p.roundedHeight_bottom_collar soft
  let a := 1-2*c/d
  let b := 2*p.width.hi/d-1
  refine ⟨max a b, max_lt
    (sub_lt_self _ (by positivity))
    (by unfold b; rw [sub_lt_iff_lt_add, div_lt_iff₀ dpos]; linarith),
    fun x t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [p.cup_initial soft hd.le]
    have ht' : 2*p.width.hi/d ≤ 1-t := by
      have := ht.trans (neg_le_neg (le_max_right a b))
      dsimp [b] at this
      linarith
    exact p.roundedHeight_out soft (.inr <| by
      dsimp
      linarith only [(div_le_iff₀ dpos).mp ht'])
  · have ht' : 1-t ≤ 2*c/d := by
      have := (le_max_left a b).trans ht
      dsimp [a] at this
      linarith
    simp only [cup, sub_self, mul_zero, zero_div]
    exact h _ _ (by linarith only [(le_div_iff₀ dpos).mp ht'])

lemma separation {x y : Half}
    (h : p.low ≤ squaredRadius x.val + squaredRadius y.val)
    (hy : squaredRadius y.val ≤ p.smoothingScale) :
    exp 1 * (halfEquiv y : ℝ) ≤ halfEquiv x := by
  have g : 9 * squaredRadius y.val ≤ squaredRadius x.val := by
    unfold smoothingScale at hy; linarith only [h, hy, p.low_pos]
  simp only [squaredRadius] at g
  have hx := widen_nonneg x
  have k : 3 * widen y.val ≤ widen x.val :=
    le_of_sq_le_sq (by linarith only [g]) hx
  exact le_trans (mul_le_mul_of_nonneg_right exp_one_lt_three.le (widen_nonneg y)) k

lemma squaredRadius_sum_eq {m l v : Half} {z : Manifold.Gluing.Band}
    (h : standard.map (m, l) = (z, v)) :
    squaredRadius z.val + squaredRadius v.val = squaredRadius m.val + squaredRadius l.val := by
  have e : rectEquiv (z,v) = quadrantEquiv (squareEquiv (m,l)) := by rw [← h]; exact rectEquiv.apply_symm_apply _
  change halfPlaneRadiusSq (rectEquiv (z, v)) = quadrantRadiusSq (squareEquiv (m, l))
  rw [e, quadrantEquiv_apply, radiusSq_roundQuadrant]

lemma depth_smoothingScale {m l v : Half} {z : Manifold.Gluing.Band}
    (h : standard.map (m, l) = (z, v))
    (k : p.low ≤ squaredRadius m.val + squaredRadius l.val)
    (hv : squaredRadius v.val < p.smoothingScale) :
    squaredRadius m.val < p.smoothingScale ∨ squaredRadius l.val < p.smoothingScale := by
  rw [← squaredRadius_sum_eq h] at k
  rcases Band.pos_or_neg z with ⟨x,rfl⟩|⟨x,rfl⟩
  · have e : standard.map (v, x) = _ :=
      Rounding.roundSquare_right _ _ (p.separation k hv.le)
    left
    rwa [(Prod.mk.inj (standard.map.injective (h.trans e.symm))).1]
  · change _ ≤ squaredRadius (-x.val) + _ at k
    rw [squaredRadius_neg] at k
    have e : standard.map (x, v) = _ :=
      Rounding.roundSquare_left _ _ (p.separation k hv.le)
    right
    rwa [(Prod.mk.inj (standard.map.injective (h.trans e.symm))).2]

lemma smoothRadius_sum_eq {m l v : Half} {z : Manifold.Gluing.Band}
    (h : standard.map (m, l) = (z, v))
    (k : p.low ≤ squaredRadius m.val + squaredRadius l.val) :
    squaredRadius z.val + p.smoothRadius true (squaredRadius v.val) =
    p.smoothRadius true (squaredRadius l.val) + p.smoothRadius true (squaredRadius m.val) := by
  rcases le_or_gt (squaredRadius l.val) p.smoothingScale with hl|hl
  · have e : standard.map (m, l) = _ :=
      Rounding.roundSquare_left _ _ (p.separation k hl)
    have hm : p.smoothingScale ≤ squaredRadius m.val := by linarith only [k,hl,p.smoothingScale_small]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.symm.trans e)
    change squaredRadius (-m.val) + _ = _
    rw [squaredRadius_neg, p.smoothRadius_eq_self true hm, add_comm]
  rw [p.smoothRadius_eq_self true hl.le]
  rcases le_or_gt (squaredRadius m.val) p.smoothingScale with hm|hm
  · rw [add_comm] at k
    have e : standard.map (m, l) = _ :=
      Rounding.roundSquare_right _ _ (p.separation k hm)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.symm.trans e)
    rfl
  have hv : p.smoothingScale ≤ squaredRadius v.val := by
    by_contra! hh
    exact (p.depth_smoothingScale h k hh).elim hm.not_gt hl.not_gt
  rw [p.smoothRadius_eq_self true hm.le, p.smoothRadius_eq_self true hv, squaredRadius_sum_eq h,
      add_comm]

/-- Exact restriction. -/
lemma roundedHeight_pattern {m l v : Half} {z : Manifold.Gluing.Band}
    (h : standard.map (m, l) = (z, v)) :
    p.roundedHeight false (z.val, v.val) = p.roundedHeight true (l.val, m.val) := by
  rw [p.roundedHeight_inside false (abs_lt.mpr z.2) v.2.2,
    p.roundedHeight_inside true (by rw [abs_of_nonneg l.2.1]; exact l.2.2) m.2.2,
    p.vertical_eq v.2.1, p.vertical_eq m.2.1]
  change p.heightProfile (squaredRadius z.val + p.smoothRadius true (squaredRadius v.val)) =
    p.heightProfile (p.smoothRadius true (squaredRadius l.val) + p.smoothRadius true (squaredRadius m.val))
  rcases le_total p.low (squaredRadius m.val + squaredRadius l.val) with k|k
  · rw [p.smoothRadius_sum_eq h k]
  rw [p.heightProfile_eq_one, p.heightProfile_eq_one]
  · rw [add_comm]
    exact le_trans (add_le_add (p.smoothRadius_le true (squaredRadius_nonneg _))
        (p.smoothRadius_le true (squaredRadius_nonneg _))) k
  · rw [← squaredRadius_sum_eq h] at k
    exact le_trans (add_le_add le_rfl (p.smoothRadius_le true (squaredRadius_nonneg _))) k

end Profile
end Excision.SeamIsotopy.Radial

end

end OAI.Geometry.ExoticSphere
