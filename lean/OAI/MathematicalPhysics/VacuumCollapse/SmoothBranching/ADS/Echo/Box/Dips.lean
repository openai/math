module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Soft

/-!
# Canonical strips

See qecho and qpackwall. We also provide the motion contract, using the
rephasing-follow argument and interpolation argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Stencil
open ZoomCalc Wave Box.Bracket Strip Set

open Soft

/-! ## A single dip -/

section
variable [Zoom] {e w x : K} {p : ℝ}

def leg (e x : K) := KC.abs (KC.mk e x)

lemma dip_eq (e w x : K) :
    dip e w x = e + (leg e (x-w) + leg e (x+w)) / 2 - w := by
  unfold dip leg KC.abs
  simp [KC.normSq_apply]

lemma leg_left (e x) : |e| ≤ leg e x := by simpa [leg] using KC.abs_re_le_abs (KC.mk e x)

lemma leg_right (e x) : |x| ≤ leg e x := by simpa [leg] using KC.abs_im_le_abs (KC.mk e x)

lemma leg_le (e x) : leg e x ≤ |e| + |x| := by
  rw [leg, show KC.mk e x = (e:KC) + (x:KC) * KC.I by ext <;> simp]
  exact (KC.abs_add_le ..).trans (by rw [KC.abs_mul, KC.abs_I, mul_one, KC.abs_ofK, KC.abs_ofK])

lemma leg_shift (e x e' x') : |leg e x - leg e' x'| ≤ |e-e'| + |x-x'| := by
  have h (e x e' x') : leg e x - leg e' x' ≤ |e-e'| + |x-x'| := by
    refine le_trans ?_ (leg_le _ _)
    unfold leg
    rw [sub_le_iff_le_add]
    exact le_trans (by rw [show KC.mk (e-e') (x-x') + KC.mk e' x' = KC.mk e x by ext <;> simp])
      (KC.abs_add_le _ _)
  exact abs_sub_le_iff.mpr ⟨h .., by rw [abs_sub_comm e, abs_sub_comm x]; exact h ..⟩

lemma dip_neg (e w x) : dip e w (-x) = dip e w x := by
  rw [dip, dip, show -x-w=-(x+w) by ring, show -x+w=-(x-w) by ring, neg_sq, neg_sq]
  ring

lemma dip_abs (e w x) : dip e w |x| = dip e w x := by
  rcases abs_choice x with h|h
  · rw [h]
  · rw [h, dip_neg]

def depth (w x : K) := max (|x|-w) 0

lemma depth_nn (w x) : 0 ≤ depth w x := le_max_right _ _

lemma depth_high (hw : 0 ≤ w) (x) : depth w x ≤ |x| :=
  max_le (sub_le_self _ hw) (abs_nonneg _)

lemma depth_low (w x) : |x| - w ≤ depth w x := le_max_left _ _

lemma depth_id (hw : 0 ≤ w) (x) :
    depth w x = (|(|x|) - w| + |(|x|) + w|)/2 - w := by
  rw [depth, abs_of_nonneg (add_nonneg (abs_nonneg x) hw)]
  rcases le_total (|x|-w) 0 with h|h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

lemma dip_low (hw : 0 ≤ w) (e x) : e + depth w x ≤ dip e w x := by
  rw [depth_id hw, ← dip_abs, dip_eq]
  linarith [leg_right e (|x|-w), leg_right e (|x|+w)]

lemma dip_lo (hw : 0 ≤ w) (e x) : e ≤ dip e w x :=
  (le_add_of_nonneg_right (depth_nn ..)).trans (dip_low hw e x)

lemma dip_high (he : 0 < e) (hw : 0 ≤ w) (x) : dip e w x ≤ 2*e + depth w x := by
  rw [depth_id hw, ← dip_abs, dip_eq]
  linarith [leg_le e (|x|-w), leg_le e (|x|+w), abs_of_pos he]

lemma dip_cost (he : 0 < e) (hw : 0 ≤ w) :
    Price p (dip e w x) ↔ Price p e ∧ Price p (depth w x) := by
  constructor
  · intro h
    rw [← cost_max he.le (depth_nn ..)]
    exact h.of_le (add_nonneg he.le (depth_nn ..)) (dip_low hw ..)
  · exact fun ⟨h, g⟩ => ((p2 h).add g).of_le (he.le.trans (dip_lo hw ..)) (dip_high he hw x)

lemma dip_shift (e w x e' w' x') :
    |dip e w x - dip e' w' x'| ≤ 2*(|e-e'| + |w-w'|) + |x-x'| := by
  have a := abs_le.mp (leg_shift e (x-w) e' (x'-w'))
  have b := abs_le.mp (leg_shift e (x+w) e' (x'+w'))
  rw [sub_sub_sub_comm x w] at a
  rw [add_sub_add_comm x w] at b
  rw [dip_eq, dip_eq, abs_le]
  have c := abs_add_le (x-x') (w-w')
  have d := abs_add_le (x-x') (-(w-w'))
  rw [abs_neg, ← sub_eq_add_neg] at d
  have e₁ := abs_le.mp (le_refl |e-e'|)
  have w₁ := abs_le.mp (le_refl |w-w'|)
  constructor <;> linarith

lemma sin_tri (x y : K) : |K.sin x| - |K.sin y| ≤ |K.sin (x-y)| := by
  rw [sub_le_iff_le_add]
  conv_lhs => rw [← sub_add_cancel x y, K.sin_add]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (K.abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (K.abs_cos_le_one _))

lemma dip_lip (e w x y) :
    |dip e w (K.sin x) - dip e w (K.sin y)| ≤ |K.sin (x-y)| := by
  have h := dip_shift e w |K.sin x| e w |K.sin y|
  rw [dip_abs, dip_abs, sub_self, sub_self, abs_zero, add_zero, mul_zero, zero_add] at h
  exact h.trans (abs_sub_le_iff.mpr ⟨sin_tri x y, by
    rw [← neg_sub y, K.sin_neg, abs_neg]; exact sin_tri y x⟩)

lemma dip_price {e w x e' w' x'} (he : Price p (e-e')) (hw : Price p (w-w')) (hx : Price p (x-x')) :
    Price p (dip e w x - dip e' w' x') :=
  ((p2 (he.abs.add hw.abs)).add hx.abs).of_abs_le ((dip_shift ..).trans (le_abs_self _))

lemma dip_gt {e w x e' w' x'} (he : High p (e-e')) (hw : High p (w-w')) (hx : High p (x-x')) :
    High p (dip e w x - dip e' w' x') :=
  ((h2 (he.abs.add hw.abs)).add hx.abs).of_abs_le ((dip_shift ..).trans (le_abs_self _))

lemma leg_low (he : 0 < e) (hw : 0 ≤ w) (hl : Low p (dip e w x)) {y}
    (hy : depth w x ≤ |y|) : Low p (KC.mk e y) := by
  intro h
  rw [high_kc_iff, KC.mk_re, KC.mk_im] at h
  have hd := h.2.of_abs_le (by rwa [abs_of_nonneg (depth_nn w x)])
  exact hl (((h2 h.1).add hd).of_abs_le (by
    rw [abs_of_nonneg (he.le.trans (dip_lo hw ..))]
    exact (dip_high he hw x).trans (le_abs_self _)))

lemma leg_arc [ElemTheory] {e x} (ae : Arc e) (ax : Arc x)
    (hp : Low p (KC.mk (e 0) (x 0)))
    (he : ∀ t ∈ delta, High p (e t - e 0)) (hx : ∀ t ∈ delta, High p (x t - x 0)) :
    Arc (fun t => leg (e t) (x t)) :=
  hol_norm hp (ae.mk ax) fun t ht => high_kc_iff.mpr (by simp; exact ⟨he t ht, hx t ht⟩)

lemma dip_steady [ElemTheory] {e w x}
    (ae : Arc e) (aw : Arc w) (ax : Arc x)
    (pe : ∀ t ∈ delta, 0 < e t) (pw : ∀ t ∈ delta, 0 ≤ w t)
    (hp : Low p (dip (e 0) (w 0) (x 0)))
    (he : ∀ t ∈ delta, High p (e t - e 0))
    (hw : ∀ t ∈ delta, High p (w t - w 0))
    (hx : ∀ t ∈ delta, High p (x t - x 0)) :
    Steady (fun t => dip (e t) (w t) (x t)) where
  pos t ht := (pe t ht).trans_le (dip_lo (pw t ht) ..)
  fixed := by
    obtain ⟨_, hq⟩ := exists_exact hp.ne_zero
    exact ⟨_, fun _ ht => hq.also ((dip_gt (he _ ht) (hw _ ht) (hx _ ht)).mono (hq.price.le hp))⟩
  arc := by
    have le0 := leg_low (pe 0 zero_mem_delta) (pw 0 zero_mem_delta) hp (y := x 0 - w 0)
    have le1 := leg_low (pe 0 zero_mem_delta) (pw 0 zero_mem_delta) hp (y := x 0 + w 0)
    simp only [dip_eq, div_eq_mul_inv]
    refine (ae.add (((leg_arc ae (ax.sub aw) (le0 ?_) he ?_).add
      (leg_arc ae (ax.add aw) (le1 ?_) he ?_)).mul (.const _))).sub aw
    · exact max_le (by
        have h := abs_add_le (x 0-w 0) (w 0)
        rwa [sub_add_cancel, abs_of_nonneg (pw 0 zero_mem_delta), ← sub_le_iff_le_add] at h)
        (abs_nonneg _)
    · intro t ht; rw [sub_sub_sub_comm]; exact (hx t ht).sub (hw t ht)
    · exact max_le (by
        have h := abs_add_le (x 0+w 0) (-(w 0))
        rwa [add_neg_cancel_right, abs_neg, abs_of_nonneg (pw 0 zero_mem_delta), ← sub_le_iff_le_add] at h)
        (abs_nonneg _)
    · intro t ht; rw [add_sub_add_comm]; exact (hx t ht).add (hw t ht)

lemma lifts_dip {X R : Type} [Reps X R] {e w x : X → K} {U : Set X}
    (he : LiftsOn e U) (hw : LiftsOn w U) (hx : LiftsOn x U) :
    LiftsOn (fun t => dip (e t) (w t) (x t)) U :=
  (he.add (((he.pow 2 |>.add ((hx.sub hw).pow 2)).sqrt.add
    ((he.pow 2).add ((hx.add hw).pow 2)).sqrt).div (.const 2) (by intros; norm_num))).sub hw

end

/-! ## Comparing the dips -/

variable [Request] [Design] [Block] [Loom] {k p : ℝ}
local notation "d" => (3 * Jj)

def offset (g : Grid) (i : Site) (t : K) := K.sin (t - g.q i)

structure Spec (g : Grid) (e w : K) (k : ℝ) : Prop where
  reg : g.Reg k
  param : DipOK g e w k

namespace Spec
open Classical
variable {g : Grid} {e w t : K} {i : Site} (h : Spec g e w k)
local notation "E" => Strip.level g e
local notation "W" => Strip.window w
local notation "L" => Strip.L (narrow g e w)

lemma base (hg : g.Reg k) : Spec g (g.u 0) 0 k := ⟨hg, .base hg⟩

include h

section
variable (hi : g.u i ≠ 0)
include hi

lemma pe : 0 < E i := by
  by_cases h0 : i = 0
  · subst i; rw [level, ite_eq_left rfl]; exact h.param.pos hi
  · rw [level, ite_eq_right h0]; exact active_pos h.reg hi

lemma low : Low k (E i) := by
  refine low_inv (h.pe hi).ne' ?_
  by_cases h0 : i = 0
  · subst i; rw [level, ite_eq_left rfl]; exact h.param.lower hi
  · rw [level, ite_eq_right h0]; exact h.reg.lower _

lemma upper (hp : Price p (g.u i)) : Price p (E i) := by
  by_cases h0 : i = 0
  · subst i; rw [level, ite_eq_left rfl]; exact (ratio_price hi).mp (h.param.upper hi) _ hp
  · rw [level, ite_eq_right h0]; exact hp

lemma cheap : Price d (E i) :=
  h.upper hi ((h.reg.small.apply i).mono (by linarith [Jpos]))

lemma pw : 0 ≤ W i := by
  by_cases h0 : i = 0
  · subst i; rw [window, ite_eq_left rfl]; exact h.param.window hi
  · rw [window, ite_eq_right h0]

lemma high : High d (W i) := by
  by_cases h0 : i = 0
  · subst i; rw [window, ite_eq_left rfl]
    have hw := (h.param.small hi).mul (h.reg.small.apply 0)
    rw [div_mul_cancel₀ _ hi] at hw
    exact hw.high (by linarith [Jpos])
  · rw [window, ite_eq_right h0]; exact .zero

lemma pd (x) : 0 < dip (E i) (W i) x :=
  (h.pe hi).trans_le (dip_lo (h.pw hi) ..)

variable [IntegrationTheory]

lemma posAt (t) : 0 < dipAt g e w i t := pos (h.pd hi _) cap_pos

lemma farAt (hf : ¬ |offset g i t| ≤ 2*cap) : dipAt g e w i t = cap := by
  refine plateauR cap_pos ?_
  change _ ≤ dip _ _ (offset g i t)
  linarith [dip_low (h.pw hi) (E i) (offset g i t), depth_low (W i) (offset g i t),
    high_lt cap_pos Rephase.cap_ex.low (h2 (h.high hi)), h.pe hi]

lemma lipAt (t s) :
    |dipAt g e w i t - dipAt g e w i s| ≤ |K.sin (t-s)| := by
  refine lip (h.pd hi _) cap_pos (h.pd hi _) cap_pos ?_
    (by rw [sub_self, abs_zero]; exact abs_nonneg _)
  exact (dip_lip ..).trans (by rw [sub_sub_sub_cancel_right])

end

omit h in
lemma near_of_le (hn : |offset g i t| ≤ 2*cap) : Price d (offset g i t) :=
  (p2 Rephase.cap_ex.price).of_abs_le (hn.trans (le_abs_self _))

omit h in
lemma far_width (hf : ¬ ∃ i, g.u i ≠ 0 ∧ |offset g i t| ≤ 2*cap) : L t = cap := by
  change narrowWidth .. = _
  unfold narrowWidth; exact dite_eq_right hf

omit h in
lemma cases_width : L t = cap ∨ ∃ i, g.u i ≠ 0 ∧ Price d (offset g i t) ∧ L t = dipAt g e w i t := by
  change narrowWidth .. = _ ∨ _
  by_cases hx : ∃ i, g.u i ≠ 0 ∧ |offset g i t| ≤ 2*cap
  · right
    exact ⟨hx.choose, hx.choose_spec.1, near_of_le hx.choose_spec.2, dite_eq_left hx⟩
  · left; exact far_width hx

variable [IntegrationTheory]

lemma near (hi : g.u i ≠ 0) (hn : Price d (offset g i t)) :
    L t = dipAt g e w i t := by
  by_cases hx : ∃ i, g.u i ≠ 0 ∧ |offset g i t| ≤ 2*cap
  · have ej := separate h.reg hi hx.choose_spec.1
      ((Near.symm hn).trans (near_of_le hx.choose_spec.2))
    rw [ej]; exact dite_eq_left hx
  · exact (far_width hx).trans (h.farAt hi (fun he => hx ⟨i, hi, he⟩)).symm

lemma bounds (t) : 0 < L t ∧ L t ≤ cap := by
  rcases cases_width (g := g) (e := e) (w := w) (t := t) with hx|⟨i, hi, -, hx⟩
  · rw [hx]; exact ⟨cap_pos, le_rfl⟩
  · rw [hx]; exact ⟨h.posAt hi _, right _ cap_pos⟩

lemma minAt (t) (hi : g.u i ≠ 0) : L t ≤ dipAt g e w i t := by
  by_cases hf : |offset g i t| ≤ 2*cap
  · exact (h.near hi (near_of_le hf)).le
  · exact (h.bounds t).2.trans (h.farAt hi hf).ge

lemma lip_one (t s) : L t - L s ≤ |K.sin (t-s)| := by
  rcases cases_width (g := g) (e := e) (w := w) (t := s) with hx|⟨i, hi, -, hx⟩
  · rw [hx]; exact (sub_nonpos.mpr (h.bounds t).2).trans (abs_nonneg _)
  · rw [hx]
    exact (sub_le_sub (h.minAt t hi) le_rfl).trans
      ((le_abs_self _).trans (h.lipAt hi ..))

lemma lip_width (t s) : |L t - L s| ≤ 2 * |K.sin (t-s)| := by
  have h' := h.lip_one s t
  rw [← neg_sub t, K.sin_neg, abs_neg] at h'
  exact (abs_sub_le_iff.mpr ⟨h.lip_one t s, h'⟩).trans (by linarith [abs_nonneg (K.sin (t-s))])

/-! ## Profile -/

lemma bounded (t) : Price d (L t) :=
  Rephase.cap_ex.price.of_le (h.bounds t).1.le (h.bounds t).2

lemma by_dip (hi : g.u i ≠ 0) (hn : Price d (offset g i t)) :
    Price p (L t) ↔ Price p (dip (E i) (W i) (offset g i t)) := by
  rw [h.near hi hn]
  refine (cost (h.pd hi _) cap_pos).trans ?_
  refine or_iff_left_of_imp fun hc => ?_
  refine Price.mono ?_ (hc.le Rephase.cap_ex.low)
  exact (dip_cost (h.pe hi) (h.pw hi)).mpr
    ⟨h.cheap hi, hn.abs.of_le (depth_nn ..) (depth_high (h.pw hi) _)⟩

lemma profile (hi : g.u i ≠ 0) (hn : Price d (offset g i t)) :
    Price p (L t) ↔ Price p (E i) ∧ Price p (depth (W i) (offset g i t)) :=
  (h.by_dip hi hn).trans (dip_cost (h.pe hi) (h.pw hi))

lemma center (hi : g.u i ≠ 0) :
    Price p (L (g.q i)) ↔ Price p (E i) := by
  rw [h.profile hi]
  · exact and_iff_left (Price.zero.of_le (depth_nn ..)
      ((depth_high (h.pw hi) _).trans (by simp [offset])))
  · simp only [offset, sub_self, K.sin_zero]; exact .zero

lemma at_primary (hi : g.u 0 ≠ 0) : ExactPrice 0 (L (g.q 0) / e) := by
  simpa only [level, ↓reduceIte] using (ratio_exact (h.pe hi).ne').mpr (fun _ => h.center hi)

lemma by_primary (hi : g.u 0 ≠ 0) (hn : Price d (offset g 0 t)) :
    ExactPrice 0 (L t / (e + depth w (offset g 0 t))) := by
  have he := h.param.pos hi
  rw [ratio_exact ((add_pos_of_pos_of_nonneg he (depth_nn ..)).ne')]
  intro r
  rw [h.profile hi hn, cost_max he.le (depth_nn ..)]
  simp only [level, window, ↓reduceIte]

lemma plain (hi : g.u i ≠ 0) (hn : Price d (offset g i t)) (he : E i = g.u i) (hw : W i = 0) :
    Price p (L t) ↔ Price p (g.u i) ∧ Price p (offset g i t) := by
  rw [h.profile hi hn, he, hw, depth, sub_zero, max_eq_left (abs_nonneg _), price_abs_iff]

omit h in
lemma by_base (hg : g.Reg k) (hi : g.u i ≠ 0) (hn : Price d (offset g i t)) :
    Price p ((Strip.base g).L t) ↔ Price p (g.u i) ∧ Price p (offset g i t) :=
  (base hg).plain hi hn (by by_cases e : i = 0 <;> simp [level, e]) (by simp [window])

lemma refines : (narrow g e w).Refines (Strip.base g) := by
  intro s
  have hh : (Strip.base g).L s ≠ 0 := ((base h.reg).bounds s).1.ne'
  rw [ratio_price hh]
  intro p hp
  rcases cases_width (g := g) (e := g.u 0) (w := 0) (t := s) with hc|⟨j, hj, hn, -⟩
  · change (Strip.base g).L s = cap at hc
    rw [hc] at hp
    exact (h.bounded s).mono (hp.le Rephase.cap_ex.low)
  · obtain ⟨hu, hr⟩ := (by_base h.reg hj hn).mp hp
    exact (h.profile hj hn).mpr ⟨h.upper hj hu,
      hr.abs.of_le (depth_nn ..) (depth_high (h.pw hj) _)⟩

lemma fit : (narrow g e w).Fit g := by
  refine Fits.out { center := fun hi _ hp => (h.center hi).mpr (h.upper hi hp)
                    ordinary := ?_
                    primary := ?_ } h.reg (fun t => (h.bounds t).1) h.lip_width
  · intro i hi h0 t ht p
    exact (h.plain hi ht.price (ite_eq_right h0) (ite_eq_right h0)).mp
  · intro hi t ht hn p hp
    have hd := ((h.profile hi ht.price).mp hp).2
    obtain ⟨r, hr⟩ := exists_exact hi
    have hw : Price (5+r) (W 0) := by
      rw [window, ite_eq_left rfl]; exact hr.div_price_iff.mp (h.param.small hi)
    have hc := price_abs_iff.mp
      (((hd.mono (min_le_left p (5+r))).add (hw.mono (min_le_right ..))).of_le
        (abs_nonneg _) (sub_le_iff_le_add.mp (depth_low ..)))
    rcases le_total p (5+r) with he|he
    · exact hc.mono (le_min le_rfl he)
    · exact (hn (hr.div_price_iff.mpr (hc.mono (le_min he le_rfl)))).elim

lemma floor (hk : d ≤ k) (t) : Price (-k) (L t)⁻¹ := by
  obtain ⟨p, hp⟩ := exists_exact (h.bounds t).1.ne'
  refine hp.inv.price.mono (neg_le_neg ?_)
  rcases cases_width (g := g) (e := e) (w := w) (t := t) with hc|⟨j, hj, hn, -⟩
  · rw [hc] at hp
    exact (hp.price.le Rephase.cap_ex.low).trans hk
  · exact ((h.profile hj hn).mp hp.price).1.le (h.low hj)

lemma dlow (hi : g.u i ≠ 0) (hn : Price d (offset g i t)) (hp : Low p (L t)) :
    Low p (dip (E i) (W i) (offset g i t)) :=
  fun ⟨_, hq, h'⟩ => hp ⟨_, hq, (h.by_dip hi hn).mpr h'⟩

lemma regL [ArcTheory] [ElemTheory] (t) : Arc (fun z => L (t + L t * z)) := by
  obtain ⟨p, hp⟩ := exists_exact (h.bounds t).1.ne'
  have hd := (h.bounded t).le hp.low
  let x (z) := t + L t * z
  have x0 : x 0 = t := by simp [x]
  have hx i z (hz : z ∈ delta) : High p (x z - g.q i - (x 0 - g.q i)) := by
    rw [x0, sub_sub_sub_cancel_right]
    unfold x
    rw [add_sub_cancel_left]
    simpa only [add_zero] using hp.price.mul_high (show High 0 z from hz)
  have hot i z (hz : z ∈ delta) : High p (offset g i (x z) - offset g i (x 0)) :=
    let ⟨_, hq, h'⟩ := hx i z hz
    ⟨_, hq, h'.sin_sub⟩
  by_cases hm : ∃ i, g.u i ≠ 0 ∧ Price d (offset g i (x 0))
  · obtain ⟨i, hi, hn⟩ := hm
    have ax : Arc (fun z => offset g i (x z)) :=
      (((Arc.const t).add ((Arc.const _).mul .id)).sub (.const _)).sin
        fun z hz => (hx i z hz).price.mono (by linarith [Jpos])
    have as := dip_steady (.const _) (.const _) ax (fun _ _ => h.pe hi) (fun _ _ => h.pw hi)
      (h.dlow hi hn (by rw [x0]; exact hp.low))
      (by intros; rw [sub_self]; exact .zero) (by intros; rw [sub_self]; exact .zero) (hot i)
    refine (as.cap (.const cap_pos)).congr fun z hz => (h.near hi ?_).symm
    simpa only [sub_add_cancel] using ((hot i z hz).price.mono hd).add hn
  · refine (Arc.const cap).congr fun z hz => (far_width ?_).symm
    rintro ⟨i, hi, he⟩
    refine hm ⟨i, hi, ?_⟩
    simpa only [sub_sub_cancel] using
      (near_of_le (show |offset g i (x z)| ≤ _ from he)).sub ((hot i z hz).price.mono hd)

/-! ## Liftability -/

def slot (g : Grid) (e w t : K) (i : Site) : K :=
  if g.u i = 0 then cap else dipAt g e w i t

lemma least (t) : IsLeast (slot g e w t '' univ) (L t) := by
  have lo i : L t ≤ slot g e w t i :=
    by unfold slot; split; exact (h.bounds t).2; exact h.minAt _ ‹_›
  refine ⟨?_, by rintro _ ⟨i, -, rfl⟩; exact lo i⟩
  rcases cases_width (g := g) (e := e) (w := w) (t := t) with hc|⟨j, hj, -, hl⟩
  · refine ⟨0, mem_univ _, le_antisymm ?_ (lo 0)⟩
    rw [hc, slot]; split; exact le_rfl; exact right _ cap_pos
  · exact ⟨j, mem_univ _, (ite_eq_right hj).trans hl.symm⟩

end Spec

section
variable {X R : Type} [Reps X R] {U : Set X}

omit [Loom] in
lemma route {P : X → Prop} [DecidablePred P] {a b c : X → K} {r : K}
    (hc : LiftsOn c U) (hr : 0 < r)
    (yes : ∀ x ∈ U, P x → c x = 0)
    (no : ∀ x ∈ U, ¬ P x → r ≤ c x)
    (ha : LiftsOn a U) (hb : LiftsOn b U) :
    LiftsOn (fun x => if P x then a x else b x) U := by
  refine LiftsOn.glue₂ (.lt hc (.const r)) (.neK hc (.const 0)) ?_ ?_ ?_
  · intro x _; by_cases h : c x = 0; exact Or.inl (h.trans_lt hr); exact Or.inr h
  · exact (ha.mono (fun _ h => h.1)).congr fun _ h =>
      (ite_eq_left (by_contra fun hn => h.2.not_ge (no _ h.1 hn))).symm
  · exact (hb.mono (fun _ h => h.1)).congr fun _ h =>
      (ite_eq_right (fun hp => h.2 (yes _ h.1 hp))).symm

open Classical

lemma primary {a b : X → K} {i : X → Site}
    (hi : LiftsOn i U) (ha : LiftsOn a U) (hb : LiftsOn b U) :
    LiftsOn (fun x => if i x = 0 then a x else b x) U :=
  route (Site.lifts_val.comp hi (fun _ _ => mem_univ _)) zero_lt_one
    (fun _ _ h => by rw [h]; rfl)
    (fun x _ h => by
      simpa only [zero_add] using IntK.zero.add_one_le (i x).int
        ((i x).nonneg.lt_of_ne' fun he => h (Site.ext he)))
    ha hb

lemma joint [GenericAPI.CompactTheory] [IntegrationTheory]
    {g : X → Grid} {e w : X → K}
    (hg : Grid.Joint g U) (he : LiftsOn e U) (hw : LiftsOn w U)
    (h : ∀ x ∈ U, Spec (g x) (e x) (w x) k) :
    Joint (fun x => narrow (g x) (e x) (w x)) U where
  r := LiftsOn.id.snd
  L := by
    refine LiftsOn.minOn (f := fun z => Spec.slot (g z.1) (e z.1) (w z.1) z.2)
      ?_ Site.compact (fun _ hz => (h _ hz).least _)
    let S := {z : X × K | z.1 ∈ U} ×ˢ (univ : Set Site)
    have hh : LiftsOn id S := .id
    have hi := hh.fst.fst.pair hh.snd
    have hu := hg.u.comp hi (fun _ hx => hx.1)
    exact route hu (mon_pos (k+1)) (fun _ _ => id)
      (fun _ hx hi => (floor_active (h _ hx.1).reg hi).le)
      (.const _) (Soft.lifts
        (lifts_dip (primary hh.snd (he.comp hh.fst.fst fun _ hx => hx.1) hu)
          (primary hh.snd (hw.comp hh.fst.fst fun _ hx => hx.1) (.const 0))
          (hh.fst.snd.sub (hg.q.comp hi (fun _ hx => hx.1))).sin)
        (.const _) (fun _ _ => cap_pos))

end

lemma Spec.ok [GenericAPI.CompactTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    {g : Grid} {e w : K} (h : Spec g e w k) (hk : d ≤ k) :
    (narrow g e w).OK k where
  pos t := (h.bounds t).1
  bound t := (h.bounds t).2
  lip := h.lip_width
  floor := h.floor hk
  regL := h.regL
  step := .identity
  liftL :=
    let hg : Grid.Joint (fun _ : K => g) univ :=
      ⟨h.reg.lifts_q.comp LiftsOn.id.snd (fun _ _ => mem_univ _),
       h.reg.lifts_u.comp LiftsOn.id.snd (fun _ _ => mem_univ _)⟩
    (joint hg (.const _) (.const _) fun _ _ => h).L.comp
      (LiftsOn.id.pair .id) fun _ _ => mem_univ _

/-! ## Moving strips -/

structure Movie (g : K → Grid) (e w : K → K) (k : ℝ) : Prop where
  spec {t} : t ∈ delta → Spec (g t) (e t) (w t) k
  gap : Grid.GapArc g
  arc : DipArc g e w

namespace Movie
variable {g : K → Grid} {e w y : K → K} {i : Site}
local notation:max "E" t:arg => level (g t) (e t)
local notation:max "W" t:arg => window (w t)
local notation:max "L" t:arg => Strip.L (narrow (g t) (e t) (w t))

def Calm (p : ℝ) (f : K → K) : Prop :=
  Arc f ∧ ∀ t ∈ delta, Price (20+p) (f t - f 0)

variable (m : Movie g e w k)
include m

lemma init : Spec (g 0) (e 0) (w 0) k := m.spec zero_mem_delta

lemma calm (hi : (g 0).u i ≠ 0) (hp : ExactPrice p (E 0 i)) :
    Calm p (fun t => E t i) ∧ Calm p (fun t => W t i) := by
  by_cases h : i = 0
  · subst i
    simp only [level, window, ↓reduceIte] at hp ⊢
    exact ⟨⟨m.arc.level hi, fun t ht => hp.div_price_iff.mp (m.arc.rel_e hi t ht)⟩,
      m.arc.window hi, fun t ht => hp.div_price_iff.mp (m.arc.rel_w hi t ht)⟩
  · simp only [level, window, ite_eq_right h] at hp ⊢
    exact ⟨⟨(Grid.arc_iff.mp m.gap.arc).2.apply i,
      fun _ ht => hp.div_price_iff.mp (m.gap.rel_u ht i)⟩,
      .const _, fun _ _ => by rw [sub_self]; exact .zero⟩

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma motion (ay : Arc y)
    (hy : ∀ i, (g 0).u i ≠ 0 →
      (∃ t ∈ delta, |offset (g t) i (y t)| ≤ 2*cap) →
      ∀ t ∈ delta, Price 20 ((y t - (g t).q i - (y 0 - (g 0).q i)) / E 0 i)) :
    Arc (fun t => L t (y t)) ∧ ∀ t ∈ delta, Price 20 (L t (y t) / L 0 (y 0) - 1) := by
  by_cases hx : ∃ i, (g 0).u i ≠ 0 ∧ ∃ t ∈ delta, |offset (g t) i (y t)| ≤ 2*cap
  swap
  · have hf t (ht : t ∈ delta) : L t (y t) = cap :=
      Spec.far_width fun ⟨i, hi, h⟩ => hx ⟨i, (m.gap.zero_iff ht i).not.mp hi, t, ht, h⟩
    refine ⟨(Arc.const cap).congr (fun t ht => (hf t ht).symm), fun t ht => ?_⟩
    rw [hf t ht, hf 0 zero_mem_delta, div_self cap_pos.ne', sub_self]
    exact .zero
  obtain ⟨i, hi, hx⟩ := hx
  let X t := offset (g t) i (y t)
  let D t := dip (E t i) (W t i) (X t)
  obtain ⟨p, hp⟩ := exists_exact (m.init.pe hi).ne'
  obtain ⟨q, hq⟩ := exists_exact (m.init.bounds (y 0)).1.ne'
  have hd := (m.init.cheap hi).le hp.low
  obtain ⟨ce, cw⟩ := m.calm hi hp
  have cx : Calm p X :=
    let py t ht := hp.div_price_iff.mp (hy i hi hx t ht)
    ⟨(ay.sub ((Grid.arc_iff.mp m.gap.arc).1.apply i)).sin
      (fun t ht => (py t ht).mono (by linarith [Jpos])), fun t ht => (py t ht).sin_sub⟩
  have c t ht := (cx.2 t ht).mono (show d ≤ _ by linarith)
  have hn : Price d (X 0) := by
    obtain ⟨t, ht, h⟩ := hx
    rw [← sub_sub_cancel (X t) (X 0)]
    exact (Spec.near_of_le h).sub (c t ht)
  have ba := ((m.init.profile hi hn).mp hq.price).1.le hp.low
  have bb : q < 20+p := by linarith
  have act {t} (ht : t ∈ delta) := (m.gap.zero_iff ht i).not.mpr hi
  have form t (ht : t ∈ delta) : L t (y t) = softMin (D t) cap :=
    (m.spec ht).near (act ht)
      (by change Price d (X t); rw [← sub_add_cancel (X t) (X 0)]; exact (c t ht).add hn)
  have a : Steady D := dip_steady ce.1 cw.1 cx.1
    (fun _ ht => (m.spec ht).pe (act ht)) (fun _ ht => (m.spec ht).pw (act ht))
    (m.init.dlow hi hn hq.low) (fun t ht => (ce.2 t ht).high bb)
    (fun t ht => (cw.2 t ht).high bb) (fun t ht => (cx.2 t ht).high bb)
  refine ⟨(a.cap (.const cap_pos)).congr (fun t ht => (form t ht).symm), fun t ht => ?_⟩
  have gD : Price (20+q) (D t - D 0) :=
    (dip_price (ce.2 t ht) (cw.2 t ht) (cx.2 t ht)).mono (by linarith)
  rw [div_sub_one hq.low.ne_zero, hq.div_price_iff, form t ht, form 0 zero_mem_delta]
  exact gD.of_abs_le (lip (a.pos _ ht) cap_pos (a.pos 0 zero_mem_delta) cap_pos
    le_rfl (by rw [sub_self, abs_zero]; exact abs_nonneg _))

lemma follow [StepTheory] {f : K → K → K} (hf : Follow g f) :
    Slide (fun t => (narrow (g t) (e t) (w t)).recenter (f t)) k f := by
  have sh x i (hi : (g 0).u i ≠ 0)
      (hx : ∃ t ∈ delta, |offset (g t) i (f t x)| ≤ 2*cap)
      (t) (ht : t ∈ delta) :
      Price 20 ((f t x - (g t).q i - (f 0 x - (g 0).q i)) / E 0 i) := by
    obtain ⟨s, hs, h⟩ := hx
    let z := f s x - ((g s).q i - (g 0).q i)
    have hz : |K.sin (z - (g 0).q i)| ≤ 4*cap := by
      rw [show z - (g 0).q i = f s x - (g s).q i by unfold z; ring]
      exact h.trans (by linarith [cap_pos])
    have eq : z = x := (hf.step.ok hs).bijective.injective
      ((hf.shift hs hi z hz).trans (sub_add_cancel ..))
    rw [eq] at hz
    rw [hf.shift ht hi x hz, hf.step.init, id_eq, show x + (_ - _) - _ - _ = (0:K) by ring, zero_div]
    exact .zero
  have move x := m.motion (hf.step.arc x) (sh x)
  have inv x t (ht : t ∈ delta) := (hf.step.ok ht).inv_apply x
  refine ⟨hf.step, fun x => (move x).1, ?_, ?_, ?_⟩
  · intro x t ht
    have h := (move x).2 t ht
    rw [hf.step.init, id_eq] at h
    exact h
  · exact fun x => (Arc.const x).congr fun t ht => (inv x t ht).symm
  · intro x t ht
    have h0 := inv x 0 zero_mem_delta
    rw [show f 0 x = x by rw [hf.step.init, id_eq]] at h0
    change Price _ (Function.invFun (f t) (f t x) - Function.invFun (f 0) x)
    rw [inv x t ht, h0, sub_self]
    exact .zero

lemma still
    (hq : ∀ t ∈ delta, ∀ i, (g 0).u i ≠ 0 → Price 20 (((g t).q i - (g 0).q i) / E 0 i)) :
    Slide (fun t => narrow (g t) (e t) (w t)) k (fun _ => id) := by
  have move x := m.motion (.const x) (fun i hi _ t ht => by
    rw [sub_sub_sub_cancel_left, ← neg_sub ((g t).q i), neg_div]
    exact (hq t ht i hi).neg)
  exact ⟨.identity, fun x => (move x).1, fun x _ => (move x).2 _, fun x => .const x,
    fun x _ _ => by change Price _ (x - x); rw [sub_self]; exact .zero⟩

end Movie

end Stencil
end

section
open ZoomCalc Wave Stencil

theorem provideMotion [GenericAPI.CompactTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    [StepTheory] : MotionTheory where
  narrow_ok := fun hk hg hp => Spec.ok ⟨hg, hp⟩ hk
  narrow_fit := fun hg hp => Spec.fit ⟨hg, hp⟩
  narrow_joint := fun lg le lw hg hp => joint lg le lw fun x hx => ⟨hg x hx, hp x hx⟩
  narrow_refines := fun hg hp => Spec.refines ⟨hg, hp⟩
  narrow_dip := fun hg hp hi _ hn => Spec.by_primary ⟨hg, hp⟩ hi hn.price
  narrow_center := fun hg hp => Spec.at_primary ⟨hg, hp⟩
  base_dip := fun hg _ hi _ hn => (Soft.profile (Soft.active_pos hg hi)).mpr
    fun _ => Spec.by_base hg hi hn.price
  exists_follow := Bracket.existence
  narrow_slide := fun hg hp gap arc =>
    Movie.follow ⟨fun ht => ⟨hg _ ht, hp _ ht⟩, gap, arc⟩
  narrow_slide_id := fun hg hp gap arc =>
    Movie.still ⟨fun ht => ⟨hg _ ht, hp _ ht⟩, gap, arc⟩
  exists_path := fun _ ha hb => ⟨_, Soft.homotopy ha hb⟩
  of_tiny := Soft.tiny

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Box.provideMotion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
