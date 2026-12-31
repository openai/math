module

public import OAI.Analysis.AsymptoticField.FourierTransform.Definition
public import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.CIWidth


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace FourierTransform
open Filter Set
open scoped Topology

variable [Scale]

/-! Support in a ball. -/

section

variable {Y : Type*} {R S : ℝ}

namespace Short

theorem zero [Zero Y] : Short (0 : 𝓡 → Y) R :=
  fun _ _ => rfl

theorem mono [Zero Y] {f : 𝓡 → Y} (hf : Short f R) (hrs : R ≤ S) : Short f S :=
  fun _ h => hf (hrs.trans_lt h)

theorem map [Zero Y] {Z : Type*} [Zero Z] {f : 𝓡 → Y} (hf : Short f R) (φ : Y → Z)
    (hz : φ 0 = 0) : Short (fun x => φ (f x)) R :=
  fun _ h => (by simp only [hf h, hz])

theorem neg [AddGroup Y] {f : 𝓡 → Y} (hf : Short f R) : Short (-f) R :=
  hf.map _ neg_zero

theorem add [AddZeroClass Y] {f g : 𝓡 → Y} (hf : Short f R) (hg : Short g R) :
    Short (f + g) R := fun _ h => by rw [Pi.add_apply, hf h, hg h, add_zero]

theorem sub [AddGroup Y] {f g : 𝓡 → Y} (hf : Short f R) (hg : Short g R) :
    Short (f - g) R := fun _ h => by rw [Pi.sub_apply, hf h, hg h, sub_self]

theorem smul [Zero Y] {A : Type*} [SMulZeroClass A Y] {f : 𝓡 → Y} (hf : Short f R) (a : A) :
    Short (a • f) R := hf.map _ (smul_zero a)

theorem mul_right [MulZeroClass Y] {f : 𝓡 → Y} (hf : Short f R) (g : 𝓡 → Y) :
    Short (f * g) R := fun _ h => by rw [Pi.mul_apply, hf h, zero_mul]

theorem mul_left [MulZeroClass Y] {f : 𝓡 → Y} (hf : Short f R) (g : 𝓡 → Y) :
    Short (g * f) R := fun _ h => by rw [Pi.mul_apply, hf h, mul_zero]

theorem reflect [Zero Y] {f : 𝓡 → Y} (hf : Short f R) : Short (fun x => f (-x)) R :=
  fun _ h => hf (by simpa using h)

theorem translate [Zero Y] {f : 𝓡 → Y} (hf : Short f R) (s : 𝓡) :
    Short (fun x => f (x - s)) (max R ‖s‖) := by
  intro x h
  obtain ⟨hR, hs⟩ := max_lt_iff.mp h
  exact hf (by rw [um_sub_eq_left hs]; exact hR)

theorem comp_scale [Zero Y] {f : 𝓡 → Y} (hf : Short f R) {a : 𝓡} (ha : a ≠ 0) :
    Short (fun x => f (a * x)) (R / ‖a‖) :=
  fun _ h => hf (by rw [norm_mul]; exact (div_lt_iff₀' (norm_pos_iff.mpr ha)).mp h)

theorem eventually_zero [Zero Y] {f : 𝓡 → Y} (hf : Short f R) {x} (hx : R < ‖x‖) :
    f =ᶠ[𝓝 x] fun _ => 0 :=
  (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ h => hf h

theorem weighted_bound [SeminormedAddCommGroup Y] {f : 𝓡 → Y} (hs : Short f R)
    {A : ℝ} (ha : ∀ x, ‖f x‖ ≤ A) (x : 𝓡) :
    ‖x‖ * ‖f x‖ ≤ max R 0 * A := by
  have hA := ha x
  rcases lt_or_ge R ‖x‖ with hx | hx
  · have hz := (norm_nonneg _).trans hA
    rw [hs hx, norm_zero, mul_zero]
    exact mul_nonneg (le_max_right ..) hz
  · exact mul_le_mul (le_max_of_le_left hx) hA (norm_nonneg _) (le_max_right ..)

end Short

end

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {R : ℝ} {f g : 𝓡 → Y}

theorem Short.cds (hf : Short f R) (vs : List 𝓡) : Short (cds univ vs f) R :=
  fun _ hx => cds_zero_near (hf.eventually_zero hx) vs

theorem Short.cd (hf : Short f R) (v : 𝓡) : Short (dirDerivWithin univ v f) R := hf.cds [v]

theorem Short.cjet_of_lt (hs : Short f R) {x : 𝓡} (hx : R < ‖x‖) {A : ℝ} (ha : 0 ≤ A)
    {P : Set 𝓡} : JetBound P f x A :=
  (JetBound.zero ha).congr (hs.eventually_zero hx)

variable [ModelVectorSpace Y Y₀]

namespace Whole

omit [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] in
theorem zero : Whole (0 : 𝓡 → Y) :=
  ⟨NearlyInternalOn.const _, 0, Short.zero⟩

theorem neg (hf : Whole f) : Whole (-f) :=
  ⟨hf.ni.neg, by obtain ⟨r, h⟩ := hf.exists_short; exact ⟨r, h.neg⟩⟩

omit [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] in
theorem common_radius (hf : Whole f) (hg : Whole g) :
    ∃ r, Short f r ∧ Short g r :=
  let ⟨r, hr⟩ := hf.exists_short
  let ⟨s, hs⟩ := hg.exists_short
  ⟨max r s, hr.mono (le_max_left ..), hs.mono (le_max_right ..)⟩

theorem add (hf : Whole f) (hg : Whole g) : Whole (f + g) := by
  obtain ⟨_, hr, hs⟩ := hf.common_radius hg
  exact ⟨hf.ni.add hg.ni, _, hr.add hs⟩

theorem sub (hf : Whole f) (hg : Whole g) : Whole (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul (hf : Whole f) (c : 𝓡) : Whole (c • f) := by
  obtain ⟨r, h⟩ := hf.exists_short
  exact ⟨(NearlyInternalOn.const _).smul hf.ni, r, h.smul c⟩

section

omit [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

theorem comp_affine (hf : Whole f) {a : 𝓡} (ha : a ≠ 0) (b : 𝓡) :
    Whole (fun x => f (a * x + b)) := by
  refine ⟨hf.ni.after (((NearlyInternalOn.const _).mul NearlyInternalOn.id).add
    (NearlyInternalOn.const _)), ?_⟩
  obtain ⟨r, h⟩ := hf.exists_short
  refine ⟨max r ‖-b‖ / ‖a‖, ?_⟩
  simpa only [sub_neg_eq_add] using (h.translate (-b)).comp_scale ha

theorem reflect (hf : Whole f) : Whole (fun x => f (-x)) := by
  simpa only [neg_mul, one_mul, add_zero] using hf.comp_affine (neg_ne_zero.mpr one_ne_zero) 0

theorem translate (hf : Whole f) (s : 𝓡) : Whole (fun x => f (x - s)) := by
  simpa only [sub_eq_add_neg, one_mul] using hf.comp_affine one_ne_zero (-s)

end

theorem mul_right {f g : 𝓡 → 𝓒} (hf : Whole f) (hg : NearlyInternal g) : Whole (f * g) := by
  obtain ⟨r, h⟩ := hf.exists_short
  exact ⟨hf.ni.mul hg, r, h.mul_right _⟩

theorem mul_left {f g : 𝓡 → 𝓒} (hf : Whole f) (hg : NearlyInternal g) : Whole (g * f) := by
  rw [mul_comm]
  exact hf.mul_right hg

theorem const_mul {f : 𝓡 → 𝓒} (hf : Whole f) (c : 𝓒) : Whole (fun x => c * f x) :=
  hf.mul_left (NearlyInternalOn.const c)

theorem star {f : 𝓡 → 𝓒} (hf : Whole f) : Whole (star f) := by
  obtain ⟨r, h⟩ := hf.exists_short
  exact ⟨hf.ni.star, r, h.map _ (star_zero _)⟩

omit [ModelVectorSpace Y Y₀] in
theorem eq_of_eventually {y : Y} (hy : ∀ᶠ r : 𝓡 in atTop, intervalIntegral (-r) r f = y) :
    whole f = y := by
  have he : ∃ y : Y, ∀ᶠ r : 𝓡 in atTop, intervalIntegral (-r) r f = y := ⟨y, hy⟩
  have hw : ∀ᶠ r : 𝓡 in atTop, intervalIntegral (-r) r f = whole f := Classical.epsilon_spec he
  obtain ⟨_, h₁, h₂⟩ := (hw.and hy).exists
  exact h₁.symm.trans h₂

omit [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] in
theorem on (hf : Whole f) {s : Set 𝓡} : NearlyInternalOn f s := hf.ni.mono (subset_univ _)

theorem eq_intervalIntegral_of_support (hf : Whole f) {a b : 𝓡} (hs : Function.support f ⊆ Icc a b) :
    whole f = intervalIntegral a b f := by
  apply eq_of_eventually
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with _ h₁ h₂
  exact intervalIntegral_on_support (neg_le.mp h₁) h₂ hf.ni
    (fun _ hx => by_contra fun hn => hx (hs hn))

/-- Recover the whole-line integral on any sufficiently large interval. -/
theorem eq_intervalIntegral_of_short (hf : Whole f) (h : Short f R) {a b : 𝓡}
    (ha : a < 0) (hb : 0 < b) (ha' : R < ‖a‖) (hb' : R < ‖b‖) :
    whole f = intervalIntegral a b f := by
  refine hf.eq_intervalIntegral_of_support fun x hx =>
    ⟨le_of_not_gt fun e => hx (h (ha'.trans_le ?_)),
     le_of_not_gt fun e => hx (h (hb'.trans_le (norm_mono hb.le e.le)))⟩
  simpa using norm_mono (neg_nonneg.mpr ha.le) (neg_le_neg e.le)

theorem eq_intervalIntegral (hf : Whole f) (h : Short f R) {r : 𝓡} (hp : 0 < r) (hr : R < ‖r‖) :
    whole f = intervalIntegral (-r) r f :=
  hf.eq_intervalIntegral_of_short h (neg_lt_zero.mpr hp) hp ((norm_neg r).symm ▸ hr) hr

theorem eventually_eq_intervalIntegral (hf : Whole f) :
    ∀ᶠ r : 𝓡 in atTop, whole f = intervalIntegral (-r) r f := by
  obtain ⟨r, hr⟩ := hf.exists_short
  obtain ⟨x, hx, h⟩ := exists_col_pos_gt r
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hf.eq_intervalIntegral hr (hx.trans_le hy) (h.trans_le (norm_mono hx.le hy))

end Whole

/-! Regularity extension by zero (NI follows by explicit clamping). -/

omit [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] in
theorem Short.whole_of_local (h : Short f R) {S : ℝ} (hs : R < S)
    (hf : NearlyInternalOn f {x | ‖x‖ < S}) : Whole f := by
  refine ⟨?_, R, h⟩
  by_cases hr : R < 0
  · exact (NearlyInternalOn.const 0).congr fun x _ => h (hr.trans_le (norm_nonneg x))
  obtain ⟨r, h₁, h₂⟩ := exists_between hs
  obtain ⟨a, ha, he⟩ := exists_col_pos ((not_lt.mp hr).trans_lt h₁)
  let g (x : 𝓡) := max (-a) (min a x)
  have hg : NearlyInternal g := (NearlyInternalOn.const _).max
    ((NearlyInternalOn.const _).min NearlyInternalOn.id)
  have ha' : -a ≤ a := (neg_nonpos.mpr ha.le).trans ha.le
  have hm (x : 𝓡) : ‖g x‖ < S := by
    suffices ‖g x‖ ≤ ‖a‖ from this.trans_lt (he.trans_lt h₂)
    have habs : |g x| ≤ a :=
      abs_le.mpr ⟨le_max_left .., max_le ha' (min_le_left ..)⟩
    simpa only [norm_abs_eq_norm] using norm_mono (abs_nonneg _) habs
  refine (hf.comp hg (fun x _ => hm x)).congr fun x _ => ?_
  change f x = f (max (-a) (min a x))
  have hp := h₁.trans_eq he.symm
  rcases le_total a x with hax | hax
  · rw [min_eq_left hax, max_eq_right ha', h hp, h (hp.trans_le (norm_mono ha.le hax))]
  rw [min_eq_right hax]
  rcases le_total (-a) x with hl | hl
  · rw [max_eq_right hl]
  · have hn : ‖a‖ ≤ ‖x‖ := by simpa using norm_mono ha.le (le_neg.mpr hl)
    rw [max_eq_left hl, h (hp.trans_le hn), h (by simpa using hp)]

theorem Short.regular_of_local (h : Short f R) {S : ℝ} (hs : R < S)
    (hf : RegularOn f {x | ‖x‖ < S}) : Regular f := by
  have ho : IsOpen {x : 𝓡 | ‖x‖ < S} := isOpen_lt continuous_norm continuous_const
  have hu : UniqueDiffOn 𝓡 (univ : Set 𝓡) := uniqueDiffOn_univ
  refine (regularOn_iff_cds hu).mpr fun vs => ?_
  have hd := hf.cds_univ ho vs
  have hshort := h.cds vs
  refine ⟨(hshort.whole_of_local hs hd.ni).ni, fun x _ => ?_⟩
  apply DifferentiableAt.differentiableWithinAt
  rcases lt_or_ge R ‖x‖ with hx | hx
  · exact (differentiableAt_const _).congr_of_eventuallyEq (hshort.eventually_zero hx)
  · exact (hd.regAt (ho.mem_nhds (hx.trans_lt hs))).diff

/-! Integral identities. -/

theorem whole_zero : whole (fun _ : 𝓡 => (0 : Y)) = 0 :=
  Whole.eq_of_eventually (Eventually.of_forall fun _ => by rw [intervalIntegral_const, smul_zero])

theorem whole_neg (hf : Whole f) : whole (fun x => -f x) = -whole f := by
  apply Whole.eq_of_eventually
  filter_upwards [hf.eventually_eq_intervalIntegral] with r hr
  rw [hr, intervalIntegral_neg hf.on]

theorem whole_add (hf : Whole f) (hg : Whole g) :
    whole (fun x => f x + g x) = whole f + whole g := by
  apply Whole.eq_of_eventually
  filter_upwards [hf.eventually_eq_intervalIntegral, hg.eventually_eq_intervalIntegral] with r h₁ h₂
  rw [h₁, h₂, intervalIntegral_add hf.on hg.on]

theorem whole_sub (hf : Whole f) (hg : Whole g) :
    whole (fun x => f x - g x) = whole f - whole g := by
  simp only [sub_eq_add_neg]
  rw [← whole_neg hg]
  exact whole_add hf hg.neg

theorem whole_smul (hf : Whole f) (c : 𝓡) :
    whole (fun x => c • f x) = c • whole f := by
  apply Whole.eq_of_eventually
  filter_upwards [hf.eventually_eq_intervalIntegral] with r hr
  rw [hr, intervalIntegral_smul hf.on]

theorem whole_clm [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    [FiniteDimensional 𝓡 Y] (hf : Whole f) (L : Y →L[𝓡] X) :
    whole (fun x => L (f x)) = L (whole f) := by
  apply Whole.eq_of_eventually
  filter_upwards [hf.eventually_eq_intervalIntegral] with r hr
  rw [hr, intervalIntegral_clm hf.on]

theorem whole_const_mul {f : 𝓡 → 𝓒} (hf : Whole f) (c : 𝓒) :
    whole (fun x => c * f x) = c * whole f :=
  whole_clm hf (LinearMap.mul 𝓡 𝓒 c).toContinuousLinearMap

theorem whole_mul_const {f : 𝓡 → 𝓒} (hf : Whole f) (c : 𝓒) :
    whole (fun x => f x * c) = whole f * c := by
  simpa only [mul_comm c] using whole_const_mul hf c

theorem whole_mono {f g : 𝓡 → 𝓡} (hf : Whole f) (hg : Whole g) (h : f ≤ g) :
    whole f ≤ whole g := by
  obtain ⟨r, hr, h₁, h₂⟩ := ((eventually_ge_atTop 0).and
    (hf.eventually_eq_intervalIntegral.and hg.eventually_eq_intervalIntegral)).exists
  rw [h₁, h₂]
  exact intervalIntegral_mono ((neg_nonpos.mpr hr).trans hr) hf.on hg.on fun x _ => h x

theorem whole_ofReal {f : 𝓡 → 𝓡} (hf : Whole f) :
    whole (fun x => (f x : 𝓒)) = ((whole f : 𝓡) : 𝓒) :=
  whole_clm hf (Algebra.linearMap 𝓡 𝓒).toContinuousLinearMap

theorem whole_cre {f : 𝓡 → 𝓒} (hf : Whole f) :
    whole (fun x => cre (f x)) = cre (whole f) := whole_clm hf cre

theorem whole_star {f : 𝓡 → 𝓒} (hf : Whole f) :
    whole (fun x => star (f x)) = star (whole f) :=
  whole_clm hf (starL' 𝓡).toContinuousLinearMap

theorem whole_comp_affine (hf : Whole f) {a : 𝓡} (ha : a ≠ 0) (b : 𝓡) :
    whole (fun x => f (a * x + b)) = |a|⁻¹ • whole f := by
  obtain ⟨R, h⟩ := hf.exists_short
  obtain ⟨s, hs, hr⟩ := exists_col_pos_gt R
  have ha' := abs_pos.mpr ha
  simp only [mul_comm a, add_comm _ b]
  apply Whole.eq_of_eventually
  filter_upwards [eventually_ge_atTop ((s - b) / |a|), eventually_ge_atTop ((s + b) / |a|)]
    with r h₁ h₂
  rw [eq_inv_smul_iff₀ ha'.ne']
  have hi := sub_le_iff_le_add'.mp ((div_le_iff₀ ha').mp h₁)
  have lo : s ≤ -(b + -(r * |a|)) := by
    rw [neg_add_rev, neg_neg, ← sub_eq_add_neg]
    exact le_sub_iff_add_le.mpr ((div_le_iff₀ ha').mp h₂)
  rw [hf.eq_intervalIntegral_of_short h (neg_pos.mp (hs.trans_le lo)) (hs.trans_le hi)
    (by simpa only [norm_neg] using hr.trans_le (norm_mono hs.le lo))
    (hr.trans_le (norm_mono hs.le hi))]
  rcases le_total 0 a with hp | hn
  · rw [abs_of_nonneg hp, intervalIntegral_affine hf.on, neg_mul]
  · rw [abs_of_nonpos hn, neg_smul, intervalIntegral_affine hf.on, neg_mul, mul_neg, neg_neg]
    exact (intervalIntegral_symm hf.on).symm

theorem whole_translate (hf : Whole f) (s : 𝓡) :
    whole (fun x => f (x - s)) = whole f := by
  simpa [sub_eq_add_neg] using whole_comp_affine hf one_ne_zero (-s)

theorem whole_reflect (hf : Whole f) :
    whole (fun x => f (-x)) = whole f := by
  simpa using whole_comp_affine hf (neg_ne_zero.mpr one_ne_zero) 0

theorem whole_dirDerivWithin (hf : Regular f) (h : Short f R) (v : 𝓡) :
    whole (dirDerivWithin univ v f) = 0 := by
  obtain ⟨r, hp, hr⟩ := exists_col_pos_gt R
  have hw : Whole (dirDerivWithin univ v f) := ⟨(hf.cd uniqueDiffOn_univ v).ni, _, h.cd v⟩
  rw [hw.eq_intervalIntegral (h.cd v) hp hr, intervalIntegral_dirDerivWithin hf,
    h hr, h (by simpa using hr), sub_self, smul_zero]

theorem whole_parts {f g : 𝓡 → 𝓒} (hf : Regular f) (hs : Short f R) (hg : Regular g) (v : 𝓡) :
    whole (fun x => g x * dirDerivWithin univ v f x) =
      -whole (fun x => dirDerivWithin univ v g x * f x) := by
  have wf : Whole f := ⟨hf.ni, _, hs⟩
  have wd : Whole (dirDerivWithin univ v f) := ⟨(hf.cd uniqueDiffOn_univ v).ni, _, hs.cd v⟩
  have e : dirDerivWithin univ v (fun x => g x * f x) =
      fun x => dirDerivWithin univ v g x * f x + g x * dirDerivWithin univ v f x :=
    funext fun _ => (hg.regAt univ_mem).cdr.dirDerivWithin_mul (hf.regAt univ_mem).cdr _
  have hz := whole_dirDerivWithin (hg.mul hf) (hs.mul_left _) v
  rw [e] at hz
  have ha := whole_add (wf.mul_left (hg.cd uniqueDiffOn_univ v).ni) (wd.mul_left hg.ni)
  exact eq_neg_of_add_eq_zero_right (ha.symm.trans hz)

/-! Bounds. -/

theorem Whole.bounded (hf : Whole f) : ∃ A, ∀ x, ‖f x‖ ≤ A := by
  obtain ⟨r, hs⟩ := hf.exists_short
  obtain ⟨A, hA, h⟩ := NearlyInternal.ball_bound hf.ni r
  refine ⟨A, fun x => ?_⟩
  rcases le_or_gt ‖x‖ r with hx | hx
  · exact h x hx
  · simpa [hs hx] using hA

theorem norm_whole_le_of_centers (hf : Whole f) (s : Finset 𝓡) {A : ℝ}
    (h : ∀ x, ∃ p ∈ s, ‖x - p‖ * ‖f x‖ ≤ A) : ‖whole f‖ ≤ A := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  obtain ⟨r, hr⟩ := hf.eventually_eq_intervalIntegral.exists
  rw [hr]
  exact norm_intervalIntegral_le_of_centers hf.on s (fun x _ => h x)

/-- The integral costs amplitude times length, no loss for the number of scales. -/
theorem norm_whole_le (hf : Whole f) {A : ℝ} (h : ∀ x, ‖x‖ * ‖f x‖ ≤ A) :
    ‖whole f‖ ≤ A :=
  norm_whole_le_of_centers hf {0} (fun x => ⟨0, Finset.mem_singleton_self _, by simpa using h x⟩)

variable [Model X X₀]

private theorem eq_whole_intervalIntegral {s : Set X} {f : X → 𝓡 → Y}
    (hf : NearlyInternalOn (Function.uncurry f) (s ×ˢ univ)) (h : ∀ p ∈ s, Short (f p) R)
    {r : 𝓡} (hr : 0 < r) (hR : R < ‖r‖) :
    EqOn (fun p => whole (f p)) (fun p => intervalIntegral (-r) r (f p)) s := by
  intro p hp
  refine Whole.eq_intervalIntegral ⟨?_, R, h p hp⟩ (h p hp) hr hR
  exact hf.comp ((NearlyInternalOn.const p).prod NearlyInternalOn.id) (fun _ hx => ⟨hp, hx⟩)

theorem NearlyInternalOn.whole {s : Set X} {f : X → 𝓡 → Y}
    (hf : NearlyInternalOn (Function.uncurry f) (s ×ˢ univ)) (h : ∀ p ∈ s, Short (f p) R) :
    NearlyInternalOn (fun p => whole (f p)) s := by
  obtain ⟨r, hr, hR⟩ := exists_col_pos_gt R
  refine NearlyInternalOn.congr (NearlyInternalOn.intervalIntegral_const ?_)
    (eq_whole_intervalIntegral hf h hr hR)
  exact hf.mono (fun _ hx => ⟨hx.1, trivial⟩)

private theorem whole₂ {f : 𝓡 → 𝓡 → Y} (hf : NearlyInternal (Function.uncurry f))
    {Rx Ry : ℝ} (hx : ∀ y, Short (fun x => f x y) Rx) (hy : ∀ x, Short (f x) Ry)
    {a b : 𝓡} (ha : 0 < a) (ha' : Rx < ‖a‖) (hb : 0 < b) (hb' : Ry < ‖b‖) :
    whole (fun x => whole (f x)) = intervalIntegral (-a) a
      (fun x => intervalIntegral (-b) b (f x)) := by
  have hs : Short (fun x => whole (f x)) Rx := by
    intro x h
    have e : f x = fun _ => 0 := funext fun y => hx y h
    exact (congrArg whole e).trans whole_zero
  have hf' := hf.mono (subset_univ (univ ×ˢ univ))
  have hw : Whole (fun x => whole (f x)) := ⟨NearlyInternalOn.whole hf' (fun x _ => hy x), _, hs⟩
  rw [hw.eq_intervalIntegral hs ha ha']
  apply intervalIntegral_congr
  exact (eq_whole_intervalIntegral hf' (fun x _ => hy x) hb hb').mono (subset_univ _)

theorem whole_swap {f : 𝓡 → 𝓡 → Y} (hf : NearlyInternal (Function.uncurry f))
    {Rx Ry : ℝ} (hx : ∀ y, Short (fun x => f x y) Rx) (hy : ∀ x, Short (f x) Ry) :
    whole (fun x => whole (f x)) = whole (fun y => whole (fun x => f x y)) := by
  obtain ⟨a, ha, ha'⟩ := exists_col_pos_gt Rx
  obtain ⟨b, hb, hb'⟩ := exists_col_pos_gt Ry
  have hf' : NearlyInternal (Function.uncurry fun y x => f x y) :=
    hf.after (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
  rw [whole₂ hf hx hy ha ha' hb hb', whole₂ hf' hy hx hb hb' ha ha']
  exact intervalIntegral_swap (hf.mono (subset_univ _))

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

/-! Smooth dependence on parameters. -/

variable {s : Set X}

omit [FiniteDimensional 𝓡 X] in
theorem Short.cds_param {f : X → 𝓡 → Y}
    (hs : IsOpen s) (h : ∀ p ∈ s, Short (f p) R) (vs : List X) {p : X} (hp : p ∈ s) :
    Short (fun x => AsymptoticField.cds univ vs (fun p => f p x) p) R := by
  intro x hx
  exact cds_zero_near ((hs.eventually_mem hp).mono fun q hq => h q hq hx) vs

omit [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X] in
theorem whole_cds_param {f : X → 𝓡 → Y} (hs : IsOpen s)
    (h : ∀ p ∈ s, Short (f p) R) (vs : List X) {p : X} (hp : p ∈ s)
    (hn : NearlyInternalOn (fun q => cds univ vs (fun p => f p q.2) q.1) (s ×ˢ univ)) :
    Whole (fun x => cds univ vs (fun p => f p x) p) :=
  ⟨hn.comp ((NearlyInternalOn.const p).prod NearlyInternalOn.id) (fun _ hx => ⟨hp, hx⟩),
    R, Short.cds_param hs h vs hp⟩

/-- Parameter integration. Only near-internality in the integration variable is needed;
`hn` assumes such NI jointly for the integrand and each parameter derivative. -/
theorem regularOn_whole {f : X → 𝓡 → Y} (hs : IsOpen s)
    (hf : ∀ x, RegularOn (fun p => f p x) s)
    (hn : ∀ vs, NearlyInternalOn (fun q => cds univ vs (fun p => f p q.2) q.1) (s ×ˢ univ))
    (h : ∀ p ∈ s, Short (f p) R) :
    RegularOn (fun p => whole (f p)) s ∧
    ∀ p ∈ s, ∀ vs, cds univ vs (fun p => whole (f p)) p =
      whole (fun x => cds univ vs (fun p => f p x) p) := by
  obtain ⟨r, hr, hR⟩ := exists_col_pos_gt R
  have hc := eq_whole_intervalIntegral (f := f) (hn []) h hr hR
  obtain ⟨hrg, hd⟩ := (isNIFunctional_intervalIntegral (-r) r).regularOn_open hs (fun x _ => hf x)
    (fun vs => (hn vs).mono fun _ hq => ⟨hq.1, trivial⟩)
  refine ⟨hrg.congr hc, fun p hp vs => ?_⟩
  have hw := whole_cds_param hs h vs hp (hn vs)
  rw [cds_congr_nhds (hc.eventuallyEq_of_mem (hs.mem_nhds hp)), hd p hp,
    hw.eq_intervalIntegral (Short.cds_param hs h vs hp) hr hR]

private theorem regularOn_whole' {f : X → 𝓡 → Y}
    (hf : RegularOn (Function.uncurry f) (s ×ˢ univ)) (hs : IsOpen s)
    (h : ∀ p ∈ s, Short (f p) R) :
    RegularOn (fun p => whole (f p)) s ∧
    ∀ p ∈ s, ∀ vs, cds univ vs (fun p => whole (f p)) p =
      whole (fun x => cds univ vs (fun p => f p x) p) :=
  regularOn_whole hs
    (fun x => hf.comp (RegularOn.id.prod (RegularOn.const x)) fun _ hp => ⟨hp, trivial⟩)
    (fun vs => (hf.sliceCds_left_prod hs vs).ni) h

theorem RegOn.whole {s : Set X} {f : X → 𝓡 → Y}
    (hf : RegularOn (Function.uncurry f) (s ×ˢ univ)) (hs : IsOpen s)
    (h : ∀ p ∈ s, Short (f p) R) :
    RegularOn (fun p => whole (f p)) s := (regularOn_whole' hf hs h).1

theorem cds_whole {s : Set X} {f : X → 𝓡 → Y}
    (hf : RegularOn (Function.uncurry f) (s ×ˢ univ)) (hs : IsOpen s)
    (h : ∀ p ∈ s, Short (f p) R) (vs : List X) {p : X} (hp : p ∈ s) :
    cds univ vs (fun p => whole (f p)) p =
      whole (fun x => cds univ vs (fun p => f p x) p) :=
  (regularOn_whole' hf hs h).2 p hp vs

/-- Parameter differentiation and integration with sharp bounds. The direction set
`P` and target bound `A` are allowed to depend on the basepoint `p`. -/
theorem cjet_whole {s : Set X} {f : X → 𝓡 → Y}
    (hf : RegularOn (Function.uncurry f) (s ×ˢ univ)) (hs : IsOpen s)
    (h : ∀ p ∈ s, Short (f p) R) {P : Set X} {p : X} (hp : p ∈ s) {A : ℝ}
    (H : ∀ x, ∃ C, JetBound P (fun p => f p x) p C ∧ ‖x‖ * C ≤ A) :
    JetBound P (fun p => whole (f p)) p A := by
  refine ⟨(RegOn.whole hf hs h).regAt (hs.mem_nhds hp), fun vs hv => ?_⟩
  rw [cds_whole hf hs h vs hp]
  have hw := whole_cds_param hs h vs hp (hf.sliceCds_left_prod hs vs).ni
  refine norm_whole_le hw fun x => ?_
  obtain ⟨_, hj, hb⟩ := H x
  exact (mul_le_mul_of_nonneg_left (hj.bound vs hv) (norm_nonneg _)).trans hb

end FourierTransform

end

end OAI.Analysis.AsymptoticField
