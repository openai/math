module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Form
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Sheet

import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.StandardScale.Elem
import OAI.Analysis.AsymptoticField.SpatialIntegral.Change

/-!
# Peak calculus
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## RMS cutoff -/

section

/-- Fixed radial cutoff. -/
@[expose] def lens : AsymptoticVector3 → 𝓡 := rCut 2 1

/-- Local cutoff centered at `x`. -/
@[expose] def mask (x : AsymptoticVector3) (r : 𝓡) (y : AsymptoticVector3) : 𝓡 := lens (r⁻¹ • (y - x))

lemma lens_regular : Regular lens := regular_rCut _ _

variable {x y : AsymptoticVector3} {r : 𝓡}

lemma lens_nn (y) : 0 ≤ lens y := cstep_nonneg _

lemma lens_one (h : len y ≤ 1) : lens y = 1 := by
  apply rCut_one
  linarith only [len_dot y, pow_le_pow_left₀ (len_nn _) h 2]

lemma lens_zero (h : 2 ≤ len y) : lens y = 0 := by
  apply rCut_zero
  linarith only [len_dot y, pow_le_pow_left₀ (by norm_num) h 2]

lemma lens_support : BoundedSupport lens :=
  ⟨1, fun y hy => lens_zero (by ctrop (mode := fine) [len_nn y, hy, norm_len y])⟩

lemma mask_regular (x r) : Regular (mask x r) :=
  lens_regular.after (by fun_prop)

lemma mask_dilate (x : AsymptoticVector3) (hr : 0 < r) (y) :
    mask x r (x + r • y) = lens y := by
  rw [mask, add_sub_cancel_left, inv_smul_smul₀ hr.ne']

lemma mask_nn (x r y) : 0 ≤ mask x r y := lens_nn _

lemma mask_mono {s} (x) (hr : 0 < r) (h : r ≤ s) (y) : mask x r y ≤ mask x s y := by
  apply monotone_cstep
  simp only [one_mul, sub_le_sub_iff_left, ← len_dot, len_smul]
  ctrop (mode := sharp) [hr, h]

lemma mask_one (hr : 0 < r) (h : len (y - x) ≤ r) : mask x r y = 1 := by
  apply lens_one
  rw [len_smul]
  ctrop (mode := sharp) [hr, h, len_nn (y - x)]

lemma mask_zero (hr : 0 < r) (h : 2 * r ≤ len (y - x)) : mask x r y = 0 := by
  apply lens_zero
  rw [len_smul]
  ctrop (mode := sharp) [hr, h]

lemma mask_support (x) (hr : 0 < r) : BoundedSupport (mask x r) := by
  refine ⟨max ‖x‖ ‖r‖, fun y hy => mask_zero hr ?_⟩
  ctrop (mode := fine) [hr, len_nn (y - x), hy, norm_len (y - x)]

lemma len_center (x : AsymptoticVector3) : Continuous (fun y => len (y - x)) :=
  continuous_clen.comp (continuous_id.sub continuous_const)

open Filter Topology

lemma mask_shell (hr : 0 < r) (h : cgrad univ (mask x r) y ≠ 0) :
    r ≤ len (y - x) ∧ len (y - x) ≤ 2 * r := by
  have obs (a : 𝓡) (e : mask x r =ᶠ[𝓝 y] fun _ => a) : False := by
    apply h
    funext i
    change dirDerivWithin univ _ _ _ = 0
    rw [dirDerivWithin, fderivWithin_univ, e.fderiv_eq]
    simp
  constructor
  · by_contra! hn
    apply obs 1
    exact ((len_center x).continuousAt.eventually (gt_mem_nhds hn)).mono
      fun _ hy => mask_one hr hy.le
  · by_contra! hn
    apply obs 0
    exact ((len_center x).continuousAt.eventually (lt_mem_nhds hn)).mono
      fun _ hy => mask_zero hr hy.le

lemma mask_slope (x y) (hr : 0 < r) :
    len (cgrad univ (mask x r) y) ≼ₐ r⁻¹ := by
  by_cases h : cgrad univ (mask x r) y = 0
  · rw [h, len_zero]; exact Arch.zero _
  refine arch_pi fun i => ?_
  let u := r⁻¹ • (y - x)
  have hu : len u ≼ₐ 1 := by
    rw [len_smul]
    ctrop [hr, len_nn (y - x), (mask_shell hr h).2]
  have hlu : Limited u :=
    limited_pi.mpr fun j => limited_real.mpr (by ctrop [hu, len_coord u j])
  have av : AvReg lens := by
    unfold lens rCut dotProduct
    fun_prop (disch := simp)
  have ce' : Limited (asymptoticUnitVec i) :=
    limited_pi.mpr fun j => by rw [asymptoticUnitVec, Pi.single_apply]; split <;> simp
  have k := limited_real.mp ((av hlu).cd ce').limited
  rw [← funext (mask_dilate x hr), dirDerivWithin_on_affine, show x + r • u = y by
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]] at k
  rw [len_real, cgrad]
  ctrop [hr, k]

end

/-! ## Local RMS norm -/

section

lemma lens_space : Spaceable lens := ⟨lens_regular.ni, lens_support⟩

lemma lens_pos : 0 < ltwo lens := by
  have h : lens 0 = 1 := lens_one (by rw [len_zero]; exact zero_le_one)
  apply csqrt_pos.mpr
  refine spaceIntegral_pos (space_br lens_space lens_space) (fun _ => br_nonneg _) ?_
  refine ⟨0, ?_⟩
  rw [← len_sq, h, len_real]; simp

variable {x : AsymptoticVector3} {r : 𝓡}

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Localized field pulled back to unit scale. -/
@[expose] def focus (x : AsymptoticVector3) (r : 𝓡)
    (f : AsymptoticVector3 → X) (y : AsymptoticVector3) : X :=
  lens y • f (x + r • y)

/-- Localized field at physical scale. -/
@[expose] def crop (x : AsymptoticVector3) (r : 𝓡)
    (f : AsymptoticVector3 → X) (y : AsymptoticVector3) : X :=
  mask x r y • f y

variable [Form X]

/-- Normalized quadratic mean with smooth cutoff. At radius zero
detects the pointwise size. -/
@[expose] def rms (x : AsymptoticVector3) (r : 𝓡) (f : AsymptoticVector3 → X) : 𝓡 :=
  ltwo (focus x r f) / ltwo lens

lemma rms_nn (x r) (f : AsymptoticVector3 → X) : 0 ≤ rms x r f :=
  div_nonneg (ltwo_nn _) lens_pos.le

end

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {f g : AsymptoticVector3 → X}

lemma focus_space (hf : NearlyInternal f) : Spaceable (focus x r f) :=
  lens_space.smul_right (hf.after (by fun_prop))

lemma crop_space (hr : 0 < r) (hf : NearlyInternal f) : Spaceable (crop x r f) :=
  (show Spaceable (mask x r) from ⟨(mask_regular _ _).ni, mask_support _ hr⟩).smul_right hf

lemma crop_regular (x r) (hf : Regular f) : Regular (crop x r f) :=
  (mask_regular _ _).smul hf

variable [Form X] [FiniteDimensional 𝓡 X]

lemma rms_ni {T : Type} {T₀ : ℕ → Type} [Model T T₀] {s : Set T} {r : T → 𝓡}
    {f : T → AsymptoticVector3 → X}
    (hr : NearlyInternalOn r s)
      (hf : NearlyInternalOn (uncurry f) (s ×ˢ univ)) (x : AsymptoticVector3) :
    NearlyInternalOn (fun t => rms x (r t) (f t)) s := by
  simp only [rms, div_eq_mul_inv]
  refine NearlyInternalOn.mul (ni_ltwo ?_ ?_) (.const _)
  · exact (lens_regular.ni.after NearlyInternalOn.id.snd).smul
      (hf.comp (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const x).add
        ((hr.comp NearlyInternalOn.id.fst (fun _ he => he.1)).smul NearlyInternalOn.id.snd)))
        (fun _ he => ⟨he.1, trivial⟩))
  · obtain ⟨A, h⟩ := lens_support
    exact ⟨A, fun _ _ _ hy => by simp [focus, h _ hy]⟩

lemma rms_add (x r) (hf : NearlyInternal f) (hg : NearlyInternal g) :
    rms x r (f + g) ≤ rms x r f + rms x r g := by
  have : focus x r (f + g) = focus x r f + focus x r g := funext fun _ => smul_add ..
  rw [rms, this, rms, rms, ← add_div]
  exact div_le_div_of_nonneg_right (ltwo_add (focus_space hf) (focus_space hg)) lens_pos.le

lemma rms_smul (x r) (hf : NearlyInternal f) (c : 𝓡) :
    rms x r (c • f) = |c| * rms x r f := by
  have : focus x r (c • f) = c • focus x r f := funext fun _ => smul_comm _ c _
  rw [rms, this, ltwo_smul (focus_space hf), mul_div_assoc, rms]

lemma rms_neg (x r) (hf : NearlyInternal f) : rms x r (-f) = rms x r f := by
  simpa using rms_smul x r hf (-1)

lemma rms_sub (x r) (hf : NearlyInternal f) (hg : NearlyInternal g) :
    rms x r (f - g) ≤ rms x r f + rms x r g := by
  rw [sub_eq_add_neg, ← rms_neg x r hg]
  exact rms_add x r hf hg.neg

include X₀ in
lemma rms_const (x r) (c : X) : rms x r (fun _ => c) = len c := by
  have h : ltwo (len c • lens) = len c * ltwo lens := by
    rw [ltwo_smul lens_space, abs_of_nonneg (len_nn _)]
  rw [rms, div_eq_iff lens_pos.ne', ← h]
  refine ltwo_congr (focus_space (.const _)) (lens_space.smul_left (.const _)) (fun y => ?_)
  rw [focus, len_smul, Pi.smul_apply, len_smul, abs_of_nonneg (len_nn _), len_real, mul_comm]

include X₀ in
lemma rms_zero_radius (x) (f : AsymptoticVector3 → X) : rms x 0 f = len (f x) := by
  convert rms_const x 0 (f x) using 1
  unfold rms focus
  simp

lemma rms_bound (hf : NearlyInternal f) {a : 𝓡}
    (h : ∀ y, len y < 2 → len (f (x + r • y)) ≤ a) :
    rms x r f ≤ a := by
  have ha : 0 ≤ a := (len_nn _).trans (h 0 (by rw [len_zero]; norm_num))
  rw [rms, div_le_iff₀ lens_pos]
  refine ltwo_le_mul (focus_space hf) lens_space ha fun y => ?_
  rw [focus, len_smul, len_real, mul_comm]
  rcases lt_or_ge (len y) 2 with hy | hy
  · exact mul_le_mul_of_nonneg_right (h y hy) (abs_nonneg _)
  · rw [lens_zero hy, abs_zero, mul_zero, mul_zero]

lemma rms_cost (hf : NearlyInternal f) {A : ℝ} (h : ∀ y, len y < 2 → ‖f (x + r • y)‖ ≤ A) :
    ‖rms x r f‖ ≤ A := by
  by_contra! hn
  have ha := (norm_nonneg _).trans (h 0 (by rw [len_zero]; norm_num))
  have hp : 0 < rms x r f := by ctrop (mode := fine) [rms_nn x r f, hn, ha]
  have he : rms x r f ≤ rms x r f / 2 :=
    rms_bound hf (fun y hy => by
      ctrop (mode := fine) [hp, hn, h y hy, norm_len (f (x + r • y))])
  linarith only [hp, he]

/-- Scale factor from RMS to unnormalized L². -/
abbrev bulk (r : 𝓡) : 𝓡 := csqrt (r ^ 3) * ltwo lens

lemma bulk_pos (hr : 0 < r) : 0 < bulk r := mul_pos (csqrt_pos.mpr (pow_pos hr _)) lens_pos

lemma crop_ltwo (x) (hr : 0 < r) (hf : NearlyInternal f) :
    ltwo (crop x r f) = bulk r * rms x r f := by
  rw [bulk, rms, mul_assoc, mul_div_cancel₀ _ lens_pos.ne']
  have g := crop_space (x := x) hr hf
  have u := focus_space (x := x) (r := r) hf
  rw [← sq_eq_sq₀ (ltwo_nn _) (mul_nonneg (csqrt_nonneg _) (ltwo_nn _)),
    ltwo_sq g, mul_pow, sq_csqrt (pow_nonneg hr.le _), ltwo_sq u]
  have e := spaceIntegral_dilate (space_br g g) x hr 1
  simp only [one_smul, one_mul] at e
  rw [pair, e, pair, ← smul_eq_mul, ← spaceIntegral_smul (space_br u u)]
  exact congrArg spaceIntegral (funext fun y => by rw [crop, mask_dilate x hr]; rfl)

lemma rms_inner (hf : NearlyInternal f) {s} (hr : 0 < r) (h : r ≤ s) :
    bulk r * rms x r f ≤ bulk s * rms x s f := by
  have hs : 0 < s := hr.trans_le h
  rw [← crop_ltwo _ hr hf, ← crop_ltwo _ hs hf]
  refine ltwo_mono (crop_space hr hf) (crop_space hs hf) fun y => ?_
  rw [crop, crop, len_smul, len_smul, abs_of_nonneg (mask_nn ..), abs_of_nonneg (mask_nn ..)]
  exact mul_le_mul_of_nonneg_right (mask_mono x hr h y) (len_nn _)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [Form Y] [FiniteDimensional 𝓡 Y]
variable {g : AsymptoticVector3 → Y}

lemma rms_le_mul (x r) (hf : NearlyInternal f) (hg : NearlyInternal g) {a : 𝓡} (ha : 0 ≤ a)
    (h : ∀ y, len (f y) ≤ a * len (g y)) :
    rms x r f ≤ a * rms x r g := by
  rw [rms, rms, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right
    (ltwo_le_mul (focus_space hf) (focus_space hg) ha ?_) lens_pos.le
  intro y
  rw [focus, focus, len_smul, len_smul, mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

lemma rms_local_zero (hf : NearlyInternal f) (hr : 0 < r)
    (h : ∀ y, len (y - x) < 2 * r → f y = 0) : rms x r f = 0 := by
  refine le_antisymm (rms_bound hf (fun y hy => ?_)) (rms_nn ..)
  rw [h, len_zero]
  rw [add_sub_cancel_left, len_smul, abs_of_pos hr, mul_comm 2]
  exact mul_lt_mul_of_pos_left hy hr

end

open MovingDomain

/-! ## Maximum RMS of weighted modes -/

private lemma tail_max {w : 𝓡 → 𝓡 → 𝓡} {s : Set 𝓡}
    (hs : KSet s) (hn : s.Nonempty) (hw : NearlyInternal (uncurry w)) (hp : ∀ r k, 0 ≤ w r k)
    (D : ℝ) (h : ∀ r ∈ s, ∀ k ∈ cInt, ‖k‖ * ‖w r k‖ ≤ D) :
    ∃ r ∈ s, ∃ k ∈ cInt, ∀ t ∈ s, ∀ l ∈ cInt, w t l ≤ w r k := by
  by_cases e : ∀ r ∈ s, ∀ k ∈ cInt, w r k ≤ 0
  · obtain ⟨r, hr⟩ := hn
    exact ⟨r, hr, 0, cInt.zero_mem, fun t ht l hl => (e t ht l hl).trans (hp ..)⟩
  push Not at e
  obtain ⟨r, hr, k, hk, p⟩ := e
  obtain ⟨K, kp, big⟩ := ((Filter.eventually_gt_atTop (0 : 𝓡)).and
    (eventually_lt_norm (D / ‖w r k‖))).exists
  have trunc (t) (ht : t ∈ s) (l) (hl : l ∈ cInt) (e : w r k ≤ w t l) : l ∈ irange (-K) K :=
    ⟨hl, abs_le.mp (by ctrop (mode := fine) [kp, big, p, e, h t ht l hl])⟩
  have i : (r, k) ∈ s ×ˢ irange (-K) K := ⟨hr, trunc _ hr _ hk le_rfl⟩
  obtain ⟨⟨y, m⟩, mem, mx⟩ := (hs.prod kSet_irange).exists_isMaxOn ⟨_, i⟩
    (hw.mono (subset_univ _))
  exact ⟨y, mem.1, m, mem.2.1, fun t ht l hl =>
    (le_total (w t l) (w r k)).elim (fun e => e.trans (mx i)) (fun e =>
      mx (show (t, l) ∈ _ from ⟨ht, trunc _ ht _ hl e⟩))⟩

namespace Cap

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Form X]

private def best (p : Cap) (x : AsymptoticVector3) (r : 𝓡) (f : Sheet3 X) : 𝓡 :=
  Classical.epsilon fun k => k ∈ cInt ∧
    ∀ l ∈ cInt, rms x r (p.profile f l) ≤ rms x r (p.profile f k)

/-- Maximum local RMS over all weighted modes. For sufficiently regular `f`,
`le_peak` and `peak_mode` assert the bound and attainment.
Even for a whole interval of radii, `peak_max`, via tail decay. -/
def peak (p : Cap) (x : AsymptoticVector3) (r : 𝓡) (f : Sheet3 X) : 𝓡 :=
  rms x r (p.profile f (p.best x r f))

lemma peak_nn (p : Cap) (x r) (f : Sheet3 X) : 0 ≤ p.peak x r f := rms_nn ..

variable (p : Cap) [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {f : Sheet3 X}

private lemma weighted_max (x : AsymptoticVector3) (hf : Smooth slit f)
    {s : Set 𝓡} (hs : KSet s) (hne : s.Nonempty)
    {g : 𝓡 → 𝓡} (hg : NearlyInternal g) (hp : ∀ t, 0 ≤ g t) :
    ∃ r ∈ s, ∃ k ∈ cInt, ∀ t ∈ s, ∀ l ∈ cInt,
      g t * rms x t (p.profile f l) ≤ g r * rms x r (p.profile f k) := by
  obtain ⟨R, hr⟩ := hs.isBounded.exists_norm_le
  obtain ⟨A, ha, ag⟩ := hs.exists_bound (hg.mono (subset_univ _))
  obtain ⟨B, hb, bd⟩ := Price.finite hf.joint p (max ‖x‖ R)
  refine tail_max hs hne ?_ (fun r _ => mul_nonneg (hp r) (rms_nn ..)) (A * B) ?_
  · exact (hg.after NearlyInternalOn.id.fst).mul (rms_ni NearlyInternalOn.id.fst
      ((p.profile_ni hf.joint).after (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)) x)
  · intro r hrs k hk
    rw [norm_mul, mul_left_comm]
    refine mul_le_mul (ag r hrs) ?_ (by positivity) ha
    let d := Grade.strong
    apply (mul_le_mul_of_nonneg_right (show ‖k‖ ≤ d.toll k from le_max_right ..)
      (norm_nonneg _)).trans
    rw [← le_div_iff₀' (d.pos k)]
    refine rms_cost (p.profile_regular hf.joint k).ni (fun y hy => ?_)
    have h : ‖x + r • y‖ ≤ max ‖x‖ R := by
      ctrop (mode := fine) [hr r hrs, hy, len_nn y, norm_len y]
    exact (le_div_iff₀' (d.pos k)).mpr ((bd _ h).bound k hk)

private lemma best_spec (x r) (hf : Smooth slit f) :
    p.best x r f ∈ cInt ∧ ∀ k ∈ cInt, rms x r (p.profile f k) ≤ p.peak x r f := by
  unfold peak best
  refine Classical.epsilon_spec (show ∃ k ∈ cInt,
    ∀ l ∈ cInt, rms x r (p.profile f l) ≤ rms x r (p.profile f k) from ?_)
  obtain ⟨s, hs, k, hk, h⟩ := p.weighted_max x hf kSet_singleton (singleton_nonempty r)
    (NearlyInternalOn.const 1) (fun _ => zero_le_one)
  obtain rfl : s = r := hs
  exact ⟨k, hk, by simpa using h s rfl⟩

lemma peak_mode (x r) (hf : Smooth slit f) :
    ∃ k ∈ cInt, p.peak x r f = rms x r (p.profile f k) :=
  ⟨_, (p.best_spec x r hf).1, rfl⟩

lemma le_peak (x r) (hf : Smooth slit f) {k} (hk : k ∈ cInt) :
    rms x r (p.profile f k) ≤ p.peak x r f :=
  (p.best_spec x r hf).2 _ hk

lemma peak_max (x) (hf : Smooth slit f) {a b} (h : a ≤ b)
    {g : 𝓡 → 𝓡} (hg : NearlyInternal g) (hp : ∀ t, 0 ≤ g t) :
    ∃ r ∈ Icc a b, ∀ t ∈ Icc a b, g t * p.peak x t f ≤ g r * p.peak x r f := by
  obtain ⟨r, hr, k, hk, mx⟩ := p.weighted_max x hf kSet_Icc (nonempty_Icc.mpr h) hg hp
  refine ⟨r, hr, fun t ht => (mx t ht _ (p.best_spec x t hf).1).trans
    (mul_le_mul_of_nonneg_left (p.le_peak _ _ hf hk) (hp r))⟩

lemma peak_inner {x} (hf : Smooth slit f) {r s} (hr : 0 < r) (h : r ≤ s) :
    bulk r * p.peak x r f ≤ bulk s * p.peak x s f := by
  obtain ⟨k, hk, e⟩ := p.peak_mode x r hf
  rw [e]
  exact (rms_inner (p.profile_regular hf.joint k).ni hr h).trans
    (mul_le_mul_of_nonneg_left (p.le_peak x s hf hk)
      (bulk_pos (hr.trans_le h)).le)

lemma peak_local_zero {x} (hf : Smooth slit f) {r} (hr : 0 < r)
    (h : ∀ s ∈ slit, ∀ y, len (y - x) < 2 * r → f s y = 0) :
    p.peak x r f = 0 := by
  obtain ⟨k, -, e⟩ := p.peak_mode x r hf
  exact e.trans (rms_local_zero (p.profile_regular hf.joint k).ni hr (fun y hy =>
    p.profile_zero k (fun _ hs => h _ hs y hy)))

omit [FiniteDimensional 𝓡 X] in
lemma peak_congr (x r) {g} (h : EqOn f g slit) :
    p.peak x r f = p.peak x r g := by
  have e : p.profile f = p.profile g :=
    funext fun k => funext fun y => (p.functional k).congr (fun _ hs => congrFun (h hs) _)
  unfold peak best
  rw [e]

omit [Form X] [FiniteDimensional 𝓡 X] in
lemma profile_add {g} (hf : Smooth slit f) (hg : Smooth slit g) (k) :
    p.profile (f + g) k = p.profile f k + p.profile g k :=
  funext fun y => (p.functional k).add (hf.timeReg y).ni (hg.timeReg y).ni

lemma peak_add (x r) {g} (hf : Smooth slit f) (hg : Smooth slit g) :
    p.peak x r (f + g) ≤ p.peak x r f + p.peak x r g := by
  obtain ⟨k, hk, e⟩ := p.peak_mode x r (hf.add hg)
  rw [e, p.profile_add hf hg]
  exact (rms_add x r (p.profile_regular hf.joint k).ni (p.profile_regular hg.joint k).ni).trans
    (add_le_add (p.le_peak x r hf hk) (p.le_peak x r hg hk))

lemma peak_sub (x r) {g} (hf : Smooth slit f) (hg : Smooth slit g) :
    p.peak x r (f - g) ≤ p.peak x r f + p.peak x r g := by
  rw [sub_eq_add_neg]
  refine (p.peak_add x r hf hg.neg).trans (add_le_add le_rfl ?_)
  obtain ⟨k, hk, e⟩ := p.peak_mode x r hg.neg
  have n : p.profile (-g) k = -p.profile g k :=
    funext fun y => Lin.ident.negative.mode p k (hg.timeReg y)
  rw [e, n, rms_neg x r (p.profile_regular hg.joint k).ni]
  exact p.le_peak x r hg hk

private lemma steps (x r) (hf : Smooth slit f) {k} (hk : k ∈ cInt) :
    rms x r (p.step k (k - 1) • p.profile f (k - 1)) +
      rms x r (p.step k (k + 1) • p.profile f (k + 1)) ≤
      fixed p.radius * p.peak x r f := by
  have h (l) (hl : l ∈ cInt) :
      rms x r (p.step k l • p.profile f l) ≤ p.step k l * p.peak x r f := by
    rw [rms_smul x r (p.profile_regular hf.joint l).ni, abs_of_nonneg (p.step_nonneg ..)]
    exact mul_le_mul_of_nonneg_left (p.le_peak x r hf hl) (p.step_nonneg ..)
  refine (add_le_add (h _ (cInt.sub_mem hk cInt.one_mem))
    (h _ (cInt.add_mem hk cInt.one_mem))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (p.step_sum k) (p.peak_nn ..)

omit [Form X] [FiniteDimensional 𝓡 X] in
private lemma ni (hf : Smooth slit f) (c k : 𝓡) : NearlyInternal (c • p.profile f k) :=
  (NearlyInternalOn.const c).smul (p.profile_regular hf.joint k).ni

lemma peak_time (x r) (hf : Smooth slit f) :
    p.peak x r (fun s y => s • f s y) ≤ fixed p.radius * p.peak x r f := by
  obtain ⟨k, hk, e⟩ := p.peak_mode x r (Smooth.time.smul hf)
  have sh : p.profile (fun s y => s • f s y) k =
      p.step k (k - 1) • p.profile f (k - 1) + p.step k (k + 1) • p.profile f (k + 1) :=
    funext fun y => p.mode_shift k (hf.timeReg y)
  rw [e, sh]
  exact (rms_add x r (p.ni hf ..) (p.ni hf ..)).trans (p.steps x r hf hk)

lemma slope_rms (x r) (hf : Smooth slit f) {k} (hk : k ∈ cInt) :
    |k| * rms x r (p.profile f k) ≤ p.peak x r (dt f) := by
  have sh : k • p.profile f k =
      p.step k (k - 1) • p.profile (dt f) (k - 1) - p.step k (k + 1) • p.profile (dt f) (k + 1) :=
    funext fun y => p.mode_slope hk (hf.timeReg y) (hf.dt.timeReg y) (fun _ h => hf.slope h y)
  rw [← rms_smul x r (p.profile_regular hf.joint k).ni, sh]
  exact (rms_sub x r (p.ni hf.dt ..) (p.ni hf.dt ..)).trans
    ((p.steps x r hf.dt hk).trans
      (mul_le_of_le_one_left (p.peak_nn ..) p.radius_small))

lemma paid_peak (x r) {d A} (hf : Paid p d f A) :
    ‖p.peak x r f‖ ≤ A := by
  obtain ⟨k, hk, e⟩ := p.peak_mode x r hf.smooth
  rw [e]
  exact rms_cost (p.profile_regular hf.smooth.joint k).ni
    (fun _ _ => (hf.price _).cost hk)

end Cap

/-! ## Pointwise and Archimedean bounds for operations on peaks -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [Form Y] [FiniteDimensional 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [Form Z] [FiniteDimensional 𝓡 Z]

variable (p : Cap) (x : AsymptoticVector3) (r : 𝓡)
variable {B : X → Y → Z} {a : AsymptoticVector3 → Y} {f : Sheet3 X}

omit [Form X] [Model Y Y₀] [ModelVectorSpace Y Y₀] Y₀ [Form Y] [FiniteDimensional 𝓡 Y]
    [Form Z] [FiniteDimensional 𝓡 Z] in
lemma Bi.profile (h : Bi B) (hf : Smooth slit f) (a : AsymptoticVector3 → Y) (k y) :
    p.profile (fun s z => B (f s z) (a z)) k y = B (p.profile f k y) (a y) :=
  p.mode_clm k (h.swap.clm (a y)) (hf.timeReg y)

omit [Form Y] in
lemma Bi.peak_bound (h : Bi B) (hf : Smooth slit f) (ha : Regular a)
    {c : 𝓡} (hc : 0 ≤ c) (hb : ∀ v y, len (B v (a y)) ≤ c * len v) :
    p.peak x r (fun s z => B (f s z) (a z)) ≤ c * p.peak x r f := by
  have hg := h.smooth hf (.static ha)
  obtain ⟨k, hk, e⟩ := p.peak_mode x r hg
  refine e.trans_le ((rms_le_mul _ _ (p.profile_regular hg.joint k).ni
    (p.profile_regular hf.joint k).ni hc ?_).trans
    (mul_le_mul_of_nonneg_left (p.le_peak x r hf hk) hc))
  intro y
  rw [h.profile p hf]
  exact hb ..

lemma ABi.peak (h : ABi B) (hf : Smooth slit f) (ha : Regular a)
    (hb : ∀ y, len (a y) ≼ₐ 1) :
    p.peak x r (fun s z => B (f s z) (a z)) ≼ₐ p.peak x r f := by
  apply arch_test
  intro C hc hi
  exact Arch.of_le (p.peak_nn ..) (h.toBi.peak_bound p x r hf ha hc.le (fun v y => by
    ctrop [h.arch v (a y), hb y, hi, hc, len_nn v]))

lemma ALin.peak {L : X → Y} (h : ALin L) (hf : Smooth slit f) :
    p.peak x r (fun s z => L (f s z)) ≼ₐ p.peak x r f := by
  simpa using (ABi.smul_map h).swap.peak p x r hf (RegularOn.const 1)
    (fun _ => by rw [len_real]; ctrop)

namespace Cap

lemma arch_time (hf : Smooth slit f) :
    p.peak x r (fun s z => s • f s z) ≼ₐ p.peak x r f :=
  Arch.trans (Arch.of_le (p.peak_nn ..) (p.peak_time x r hf))
    (Arch.mul_unit (Arch.fixed_left _) (Arch.refl _))

lemma arch_add {A} {g : Sheet3 X} (hf : Smooth slit f) (hg : Smooth slit g)
    (pf : p.peak x r f ≼ₐ A) (pg : p.peak x r g ≼ₐ A) : p.peak x r (f + g) ≼ₐ A :=
  Arch.trans (Arch.of_le (p.peak_nn ..) (p.peak_add x r hf hg)) (Arch.add pf pg)

lemma arch_pi_peak {ι : Type} [Fintype ι] [Nonempty ι]
    {g : Sheet3 (ι → X)} (hg : Smooth slit g) {A}
    (h : ∀ i, p.peak x r (fun s z => g s z i) ≼ₐ A) :
    p.peak x r g ≼ₐ A := by
  classical
  have tl (i : ι) : ALin (fun x : X => (Pi.single i x : ι → X)) := by
    refine ⟨Lin.single _, fun y => arch_pi (fun j => ?_)⟩
    rw [Pi.single_apply]
    split
    · exact Arch.refl _
    · rw [len_zero]; exact Arch.zero _
  let k (i : ι) : Sheet3 (ι → X) := fun s z => Pi.single i (g s z i)
  have e : ∑ i, k i = g := by
    funext s z i
    simp only [Finset.sum_apply, k, Fintype.sum_pi_single]
  rw [← e]
  refine (Finset.sum_induction_nonempty k (fun f => Smooth slit f ∧ p.peak x r f ≼ₐ A)
    ?_ Finset.univ_nonempty ?_).2
  · exact fun _ _ l r' => ⟨l.1.add r'.1, p.arch_add x r l.1 r'.1 l.2 r'.2⟩
  · intro i _
    have a := (Lin.index i).smooth hg
    exact ⟨(tl i).toLin.smooth a, Arch.trans ((tl i).peak p x r a) (h i)⟩

end Cap

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
