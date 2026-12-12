import OAI.Geometry.ExoticSphere.Diagram.CrossingStencil
import OAI.Geometry.ExoticSphere.Western.ThroughLinks
import OAI.Geometry.Skein.RegularProfiles

/-!
A smooth step and a rounded absolute value parametrize caps in the crossing chart.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks.CrossingChart
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve
open Manifold.Surface (smoothCircle)

def stepRadius : ℝ := 1/256

lemma stepRadius_pos : 0 < stepRadius := by norm_num [stepRadius]

variable {t u w : ℝ}

/-! ## Axial tails -/

structure Tails {α : Type} (p : ℝ → α) (w : ℝ) (a b : α) : Prop where
  left : ∀ t, t ≤ -w → p t = a
  right : ∀ t, w ≤ t → p t = b

variable {α β : Type} {p : ℝ → α} {a b : α}

lemma Tails.map (h : Tails p w a b) (f : α → β) :
    Tails (fun t => f (p t)) w (f a) (f b) :=
  ⟨fun _ ht => congrArg f (h.left _ ht), fun _ ht => congrArg f (h.right _ ht)⟩

lemma Tails.mono (h : Tails p w a b) {v} (hv : w ≤ v) :
    Tails p v a b :=
  ⟨fun _ ht => h.left _ (ht.trans (neg_le_neg hv)), fun _ ht => h.right _ (hv.trans ht)⟩

lemma Tails.rev (h : Tails p w a b) :
    Tails (fun t => p (-t)) w b a :=
  ⟨fun _ ht => h.right _ (by linarith), fun _ ht => h.left _ (by linarith)⟩

lemma smoothAt_of_smooth {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (t) :
    SmoothAt R R g t :=
  smoothAt_of_global h.contMDiff _

lemma imm_of_deriv {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (k : deriv g t ≠ 0) :
    ImmersionAt R R g t :=
  LocalDiffeoAt.immersionAt (Manifold.Orientation.localDiffeoAtReal_of_deriv
      (Eventually.of_forall fun _ => h.contDiffAt) k)

lemma imm_affine (a : ℝ) {b : ℝ} (h : b ≠ 0) (t : ℝ) :
    ImmersionAt R R (fun t : ℝ => a + b*t) t :=
  imm_of_deriv (by fun_prop) (by simpa)

lemma imm_add (a : ℝ) (t : ℝ) :
    ImmersionAt R R (fun t : ℝ => a + t) t := by
  simpa using imm_affine a one_ne_zero t

def smoothStep (t : ℝ) := Real.smoothTransition (128*t + 1/2)

lemma smoothStep_smooth : ContDiff ℝ ∞ smoothStep := by unfold smoothStep; fun_prop

lemma smoothStep_smoothAt (t) : SmoothAt R R smoothStep t := smoothAt_of_smooth smoothStep_smooth _

lemma smoothStep_neg (t) : smoothStep (-t) = 1 - smoothStep t := by
  unfold smoothStep
  rw [show 128*(-t)+1/2 = 1-(128*t+1/2) by ring]
  generalize 128*t+1/2 = x
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm]
  field_simp [(Real.smoothTransition.pos_denom x).ne']
  ring

lemma smoothStep_zero : smoothStep 0 = 1/2 := by
  have := smoothStep_neg 0
  rw [neg_zero] at this
  linarith

lemma smoothStep_left (h : t ≤ -stepRadius) : smoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by unfold stepRadius at h; linarith)

lemma smoothStep_right (h : stepRadius ≤ t) : smoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by unfold stepRadius at h; linarith)

lemma smoothStep_tails : Tails smoothStep stepRadius 0 1 :=
  ⟨fun _ => smoothStep_left, fun _ => smoothStep_right⟩

lemma smoothStep_seg (t) : smoothStep t ∈ seg :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma smoothStep_deriv (h : |t| < stepRadius) : 0 < deriv smoothStep t := by
  have d : HasDerivAt (fun t : ℝ => 128*t+1/2) 128 t := by
    simpa using ((hasDerivAt_id' t).const_mul 128).add_const ((1 : ℝ)/2)
  have g : Differentiable ℝ Real.smoothTransition := by
    exact (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  rw [show deriv smoothStep t = _ from ((g _).hasDerivAt.comp t d).deriv]
  apply mul_pos (Skein.PrismEvaluation.step_d _) (by norm_num)
  obtain ⟨l, r⟩ := abs_lt.mp h
  unfold stepRadius at *
  constructor <;> linarith

def wideStep (t : ℝ) := (smoothStep t + smoothStep (t - 1/8) + smoothStep (t + 1/8))/3

lemma wideStep_smooth : ContDiff ℝ ∞ wideStep :=
  ((smoothStep_smooth.add (smoothStep_smooth.comp (by fun_prop))).add
      (smoothStep_smooth.comp (by fun_prop))).div_const _

lemma wideStep_neg (t) : wideStep (-t) = 1 - wideStep t := by
  unfold wideStep
  rw [show -t-1/8 =
      -(t+1/8) by ring, show -t+1/8 = -(t-1/8) by ring, smoothStep_neg, smoothStep_neg, smoothStep_neg]
  ring

lemma wideStep_tails : Tails wideStep (1/8+stepRadius) 0 1 := by
  constructor
  · intro t ht
    rw [wideStep, smoothStep_left, smoothStep_left, smoothStep_left] <;> linarith
  · intro t ht
    rw [wideStep, smoothStep_right, smoothStep_right, smoothStep_right] <;> linarith

lemma wideStep_seg (t) : wideStep t ∈ seg := by
  obtain ⟨a, b⟩ := smoothStep_seg t
  obtain ⟨c, d⟩ := smoothStep_seg (t - 1/8)
  obtain ⟨e, f⟩ := smoothStep_seg (t + 1/8)
  unfold wideStep
  constructor <;> linarith

lemma wideStep_mid (h : |t| ≤ 1/16) :
    wideStep t = (smoothStep t + 1)/3 := by
  obtain ⟨l, r⟩ := abs_le.mp h
  have h₁ := smoothStep_left (show t-1/8 ≤ -stepRadius by unfold stepRadius; linarith)
  have h₂ := smoothStep_right (show stepRadius ≤ t+1/8 by unfold stepRadius; linarith)
  rw [wideStep, h₁, h₂, add_zero]

lemma wideStep_deriv (h : |t| < stepRadius) : 0 < deriv wideStep t := by
  have e : wideStep =ᶠ[𝓝 t] fun t => (smoothStep t + 1)/3 :=
    (continuous_abs.continuousAt.eventually (eventually_lt_nhds h)).mono
      fun _ k => wideStep_mid (k.le.trans (by norm_num [stepRadius]))
  rw [e.deriv_eq, deriv_div_const, deriv_add_const]
  exact div_pos (smoothStep_deriv h) (by norm_num)

structure MonotoneTransition (U : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  seg (t : ℝ) : U t ∈ seg
  mono : Monotone U
  deriv_pos {t : ℝ} : |t| < stepRadius → 0 < deriv U t

lemma smoothStep_monotoneTransition : MonotoneTransition smoothStep :=
  ⟨smoothStep_smooth, smoothStep_seg,
    fun _ _ h => Real.smoothTransition.monotone (by linarith), smoothStep_deriv⟩

lemma wideStep_monotoneTransition : MonotoneTransition wideStep :=
  ⟨wideStep_smooth, wideStep_seg, fun s t h =>
    div_le_div_of_nonneg_right
      (add_le_add (add_le_add (smoothStep_monotoneTransition.mono h)
            (smoothStep_monotoneTransition.mono (by linarith)))
        (smoothStep_monotoneTransition.mono (by linarith))) (by norm_num), wideStep_deriv⟩

variable {U : ℝ → ℝ}

lemma MonotoneTransition.smoothAt (h : MonotoneTransition U) (t) : SmoothAt R R U t :=
  smoothAt_of_smooth h.smooth _

lemma MonotoneTransition.imm (h : MonotoneTransition U) (ht : |t| < stepRadius) : ImmersionAt R R U t :=
  imm_of_deriv h.smooth (h.deriv_pos ht).ne'

lemma MonotoneTransition.strict (h : MonotoneTransition U) :
    StrictMonoOn U (Icc (-stepRadius) stepRadius) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.smooth.continuous.continuousOn
  rw [interior_Icc]
  exact fun _ ht => h.deriv_pos (abs_lt.mpr ht)

lemma MonotoneTransition.before (h : MonotoneTransition U) (ht : |t| < stepRadius) (hut : u < t) : U u < U t := by
  obtain ⟨l, r⟩ := abs_lt.mp ht
  have m : max u (-stepRadius) < t := max_lt hut l
  exact (h.mono (le_max_left u _)).trans_lt
    (h.strict ⟨le_max_right .., (m.trans r).le⟩ ⟨l.le, r.le⟩ m)

lemma MonotoneTransition.after (h : MonotoneTransition U) (ht : |t| < stepRadius) (htu : t < u) : U t < U u := by
  obtain ⟨l, r⟩ := abs_lt.mp ht
  have m : t < min u stepRadius := lt_min htu r
  exact (h.strict ⟨l.le, r.le⟩ ⟨(l.trans m).le, min_le_right ..⟩ m).trans_le
    (h.mono (min_le_left ..))

lemma MonotoneTransition.resolve (h : MonotoneTransition U) (ht : |t| < stepRadius) (e : U t = U u) : t = u := by
  rcases lt_trichotomy t u with l|rfl|r
  · exact ((h.after ht l).ne e).elim
  · rfl
  · exact ((h.before ht r).ne e.symm).elim

lemma stepRadius_center : |(0:ℝ)| < stepRadius := by simpa using stepRadius_pos

def roundedAbs := (Diagram.smoothedAbs_exists stepRadius_pos).choose

lemma roundedAbs_round : Diagram.SmoothedAbs stepRadius roundedAbs :=
  (Diagram.smoothedAbs_exists stepRadius_pos).choose_spec

lemma roundedAbs_smoothAt (t) : SmoothAt R R roundedAbs t := roundedAbs_round.smooth _

lemma roundedAbs_neg (t) : roundedAbs (-t) = roundedAbs t := roundedAbs_round.even _

lemma roundedAbs_pos (t) : 0 < roundedAbs t := roundedAbs_round.pos _

lemma roundedAbs_abs (ht : stepRadius ≤ |t|) : roundedAbs t = |t| :=
  roundedAbs_round.collar _ ((half_le_self stepRadius_pos.le).trans ht)

lemma roundedAbs_right (ht : stepRadius ≤ t) : roundedAbs t = t :=
  (roundedAbs_abs (ht.trans (le_abs_self _))).trans
    (abs_of_pos (stepRadius_pos.trans_le ht))

lemma roundedAbs_left (ht : t ≤ -stepRadius) : roundedAbs t = -t := by
  rw [← roundedAbs_neg, roundedAbs_right (by linarith)]

lemma roundedAbs_lt (hw : stepRadius ≤ w) : roundedAbs t < w ↔ |t| < w := by
  rcases lt_or_ge |t| stepRadius with h|h
  · exact iff_of_true ((roundedAbs_round.small _ h).trans_le hw) (h.trans_le hw)
  rw [roundedAbs_abs h]

lemma roundedAbs_le (hw : stepRadius ≤ w) : roundedAbs t ≤ w ↔ |t| ≤ w := by
  rcases lt_or_ge |t| stepRadius with h|h
  · exact iff_of_true ((roundedAbs_round.small _ h).le.trans hw) (h.le.trans hw)
  rw [roundedAbs_abs h]

lemma roundedAbs_imm (ht : stepRadius ≤ |t|) : ImmersionAt R R roundedAbs t := by
  have h : stepRadius/2 < |t| := (half_lt_self stepRadius_pos).trans_le ht
  have p := half_pos stepRadius_pos
  rcases lt_abs.mp h with r|l
  · apply localDiffeoAt_id.immersionAt.congr
    change id =ᶠ[𝓝 t] roundedAbs
    filter_upwards [eventually_gt_nhds r] with x hx
    exact ((roundedAbs_round.collar _ (hx.le.trans (le_abs_self _))).trans
      (abs_of_pos (p.trans hx))).symm
  · have g : ImmersionAt R R (fun x : ℝ => -x) t :=
      imm_of_deriv (by fun_prop) (by simp)
    apply g.congr
    change (fun x => -x) =ᶠ[𝓝 t] roundedAbs
    filter_upwards [continuous_neg.continuousAt.eventually (eventually_gt_nhds l)]
      with x hx
    exact ((roundedAbs_round.collar _ (hx.le.trans (neg_le_abs _))).trans
      (abs_of_neg (neg_pos.mp (p.trans hx)))).symm

lemma MonotoneTransition.roundedAbs_inj (h : MonotoneTransition U) (e : U t = U u)
    (k : roundedAbs t = roundedAbs u) :
    t = u := by
  rcases lt_or_ge |t| stepRadius with l|l
  · exact h.resolve l e
  rcases lt_or_ge |u| stepRadius with r|r
  · exact (h.resolve r e.symm).symm
  rw [roundedAbs_abs l, roundedAbs_abs r] at k
  rcases abs_eq_abs.mp k with eq|rfl
  · exact eq
  rcases lt_trichotomy u 0 with n|rfl|p
  · exact False.elim (((h.before stepRadius_center n).trans
      (h.after stepRadius_center (neg_pos.mpr n))).ne e.symm)
  · simp
  · exact False.elim (((h.before stepRadius_center (neg_lt_zero.mpr p)).trans
      (h.after stepRadius_center p)).ne e)

variable {z e : ℝ}

def Sign (e : ℝ) := e = 1 ∨ e = -1

lemma sign_one : Sign 1 := .inl rfl

lemma sign_neg_one : Sign (-1) := .inr rfl

lemma Sign.ne (h : Sign e) : e ≠ 0 := by rcases h with rfl|rfl <;> norm_num

lemma Sign.abs (h : Sign e) : |e| = 1 := by rcases h with rfl|rfl <;> norm_num

def capHeight (z e t : ℝ) := z + e * roundedAbs t

lemma capHeight_neg (z e t) : capHeight z e (-t) = capHeight z e t := by
  rw [capHeight, roundedAbs_neg]; rfl

lemma capHeight_plus (z t) : z < capHeight z 1 t := by simpa [capHeight] using roundedAbs_pos t

lemma capHeight_minus (z t) : capHeight z (-1) t < z := by simpa [capHeight] using roundedAbs_pos t

lemma capHeight_smoothAt (z e t) : SmoothAt R R (capHeight z e) t :=
  (smoothAt_const (B := R) z).add ((smoothAt_const (B := R) e).mul (roundedAbs_smoothAt t))

lemma capHeight_gap (he : Sign e) (z t) : |capHeight z e t - z| = roundedAbs t := by
  rw [capHeight, add_sub_cancel_left, abs_mul, he.abs, abs_of_pos (roundedAbs_pos _), one_mul]

lemma capHeight_imm (he : Sign e) (z) (ht : stepRadius ≤ |t|) : ImmersionAt R R (capHeight z e) t :=
  (imm_affine z he.ne _).comp (roundedAbs_imm ht)

lemma MonotoneTransition.pair_inj (h : MonotoneTransition U) (he : Sign e) (x : U t = U u)
    (s : capHeight z e t = capHeight z e u) : t = u :=
  h.roundedAbs_inj x (by rw [← capHeight_gap he z, ← capHeight_gap (t := u) he z, s])

/-- Sets in the infinite window described level by level. -/
abbrev HeightSlices := ℝ → Set Torus

def trace (A : HeightSlices) : Set NodeCoordinates := {p | p.1 ∈ A p.2}

def spliceAt (z : ℝ) (A B : HeightSlices) : HeightSlices := fun s => if s ≤ z then A s else B s

/-- The trace of an infinite arch. -/
def capSlices (z e : ℝ) (p : ℝ → Torus) : HeightSlices := fun s =>
  p '' {t | capHeight z e t = s}

section

variable {f g : ℝ → Torus} {s : ℝ}

lemma capSlices_plus {q} (h : q ∈ capSlices z 1 f s) : z < s := by
  obtain ⟨t, rfl, -⟩ := h
  exact capHeight_plus _ _

lemma capSlices_minus {q} (h : q ∈ capSlices z (-1) f s) : s < z := by
  obtain ⟨t, rfl, -⟩ := h
  exact capHeight_minus _ _

lemma capSlices_plus_empty (h : s ≤ z) : capSlices z 1 f s = ∅ :=
  eq_empty_of_forall_notMem fun _ k => h.not_gt (capSlices_plus k)

lemma capSlices_minus_empty (h : z ≤ s) : capSlices z (-1) f s = ∅ :=
  eq_empty_of_forall_notMem fun _ k => h.not_gt (capSlices_minus k)

lemma capSlices_rev (z e) (f : ℝ → Torus) :
    capSlices z e (fun t => f (-t)) = capSlices z e f := by
  funext s
  ext p₀
  constructor
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨-t, capHeight_neg .., rfl⟩
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨-t, capHeight_neg .., congrArg f (neg_neg _)⟩

lemma capSlices_congr (h : ∀ t, capHeight z e t = s → f t = g t) :
    capSlices z e f s = capSlices z e g s :=
  EqOn.image_eq (fun t ht => h t ht)

lemma capSlices_outer (he : Sign e) (hw : stepRadius ≤ w) (hs : z + e*w = s) :
    capSlices z e f s = {f (-w), f w} := by
  subst s
  apply Subset.antisymm
  · rintro y ⟨t, h, rfl⟩
    have k : roundedAbs t = w := mul_left_cancel₀ he.ne (add_left_cancel h)
    have hw' : 0 ≤ w := stepRadius_pos.le.trans hw
    have et : |t| = w := le_antisymm ((roundedAbs_le hw).mp k.le)
      (not_lt.mp (mt (roundedAbs_lt hw).mpr k.ge.not_gt))
    rcases (abs_eq hw').mp et with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have h : capHeight z e w = z + e*w := by rw [capHeight,roundedAbs_right hw]
    exact pair_subset ⟨-w, (capHeight_neg ..).trans h, rfl⟩ ⟨w, h, rfl⟩

lemma capSlices_tail {d} {x y : Torus} (he : Sign e) (hd : stepRadius ≤ d) (h : Tails f d x y)
    (hs : d ≤ e*(s-z)) :
    capSlices z e f s = {x, y} := by
  rw [capSlices_outer he (hd.trans hs) (by rcases he with rfl|rfl <;> ring),
    h.left _ (neg_le_neg hs), h.right _ hs]

end

def widthParam (w t : ℝ) := -w + 2*w*t

lemma widthParam_zero (w) : widthParam w 0 = -w := by unfold widthParam; ring

lemma widthParam_one (w) : widthParam w 1 = w := by unfold widthParam; ring

lemma widthParam_mid (w) : widthParam w (1/2) = 0 := by unfold widthParam; ring

lemma widthParam_inj (hw : w ≠ 0) : Injective (widthParam w) :=
  fun _ _ e => mul_left_cancel₀ (mul_ne_zero two_ne_zero hw) (add_left_cancel e)

lemma widthParam_imm (hw : w ≠ 0) (t) : ImmersionAt R R (widthParam w) t :=
  imm_affine _ (mul_ne_zero two_ne_zero hw) t

lemma widthParam_continuous (w) : Continuous (widthParam w) := by unfold widthParam; fun_prop

lemma widthParam_deriv (w t) : HasDerivAt (widthParam w) (2*w) t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul (2*w)).const_add (-w)

lemma widthParam_gap (w t) : |widthParam w t| = |w| * |2*t-1| := by
  rw [← abs_mul]; congr 1; unfold widthParam; ring

lemma widthParam_le (w) (ht : t ∈ seg) : |widthParam w t| ≤ |w| := by
  rw [widthParam_gap]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma widthParam_lt (hw : w ≠ 0) (ht : t ∈ Ioo (0:ℝ) 1) : |widthParam w t| < |w| := by
  rw [widthParam_gap]
  apply mul_lt_of_lt_one_right (abs_pos.mpr hw)
  exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma widthParam_surj (hw : w ≠ 0) (hu : |u| ≤ |w|) : u ∈ widthParam w '' seg := by
  have h : |u / w| ≤ 1 := by
    rwa [abs_div, div_le_one (abs_pos.mpr hw)]
  obtain ⟨l, r⟩ := abs_le.mp h
  refine ⟨(u/w + 1)/2, ⟨by linarith, by linarith⟩, ?_⟩
  unfold widthParam
  field_simp
  ring

end Western.ThroughLinks.CrossingChart

end

end OAI.Geometry.ExoticSphere
