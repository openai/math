module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Bills
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Assay.AssayBoundsSmooth
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Insertion
import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.NormEstimates.Triangle
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Supplying the deck

Paying for the smooth comparison fields (Paper IV GI.h).
The filter in Smooth was local, so we budget large values only
on a tiny enlargement of the peak sets. Use a dust cover there;
for singular probes on short support we save on the rest too.
Other criteria by case: depth weights, anchoring, cancellation.

* `locker`: nonnegative budget holder paying for heights in
  a given window, with mass at most the window radius (for radius at
  least peak(-0.20)).
* `tag_cool`: velocity small near own tags.
* `fire`, `quick`: both types of singular probe.
* `sun`, `wash`: depth-weighted late probes.
* `air`: restore the anchor condition after filtering.
* `spraying`: filter all the compact primitives in parallel.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.AssayBounds.Assay
open Analysis.AsymptoticField FrameRegistration Ball Set
open PressureLaw (peak Tag)
open scoped FastCol DelayedFeedback.FastGL

variable [Scale] [p : Params]

omit [Params] in
lemma duration_norm {t} (ht : t ∈ duration) : ‖t‖ ≤ 1 :=
  (norm_mono ht.1 (ht.2.trans Age.C.good.last_lt_two.le)).trans (by simp)

lemma Active.early {R t y} (hy : Active R t y) : y.col < t :=
  sub_pos.mp ((mul_pos zero_lt_two grain_pos).trans_le hy.near.1)

lemma Active.gap {R t y} (hy : Active R t y) : ‖t - y.col‖ ≤ ‖grain‖ := by
  simpa [norm_mul] using norm_mono (sub_nonneg.mpr hy.early.le) hy.near.2

lemma Source.inside {l r a} (h : Source l r a) {t} (ht : trimSmooth r a t ≠ 0) :
    ∃ x ∈ Ico l r, x.ProjectsTo t := by
  obtain ⟨lo, hi⟩ := not_not.mp (fun hn => ht (h.packed hn))
  obtain ⟨x, hx⟩ := Hyper.exists_projectsTo t
  have xl := h.left.represents.lt hx ((lt_add_of_pos_right _ grain_pos).trans lo)
  have xr := hx.lt h.right.represents (hi.trans (sub_lt_self _ grain_pos))
  exact ⟨x, ⟨xl.le, xr⟩, hx⟩

/-! ## The locker -/

omit [Params] in
/-- Pay unit in a valuation ball, for mass at most the radius. -/
lemma base (O : 𝓡) {r : ℝ} (hr : 0 < r) :
    ∃ f : 𝓡 → 𝓡, NearlyInternal f ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, ‖f t‖ ≤ 1) ∧
      (∀ t, ‖t - O‖ ≤ r → ‖f t‖ = 1) ∧ ∀ s t, ‖intervalIntegral s t f‖ ≤ r := by
  let W := cpowN (Real.log r)
  have h : 0 < W := cpowN_pos _
  let f t := W * (W + |t - O|)⁻¹
  have p t := add_pos_of_pos_of_nonneg h (abs_nonneg (t - O))
  have v t := hr.trans_le (le_max_left r ‖t - O‖)
  have e t : ‖f t‖ = r / max r ‖t - O‖ := by
    unfold f
    rw [norm_mul, norm_inv, norm_add_of_nonneg h.le (abs_nonneg _), norm_abs_eq_norm,
      show ‖W‖ = r from norm_cpowN_log hr, div_eq_mul_inv]
  have n : NearlyInternal f := (NearlyInternalOn.const _).mul
    (((NearlyInternalOn.const _).add (NearlyInternalOn.id.sub (.const _)).abs).inv
      (fun t _ => (p t).ne'))
  refine ⟨f, n, fun t => mul_nonneg h.le (inv_nonneg.mpr (p t).le),
    fun t => by rw [e, div_le_one (v t)]; exact le_max_left ..,
    fun t ht => by rw [e, max_eq_left ht, div_self hr.ne'], fun _ _ => ?_⟩
  apply norm_intervalIntegral_le_of_center n.onSet O
  intro t _
  rw [e, ← mul_div_assoc, div_le_iff₀ (v t), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) hr.le

lemma redirect {C w s s'} (h : Envelope s C w)
    (pay : ∀ t ∈ duration, s' t ≤ ‖w t‖) :
    Envelope s' C w :=
  ⟨h.ni, h.nonneg, pay, h.size, h.budget⟩

section

variable [HarmonicTransfer.FarApart]

omit [Scale] in
lemma crest_big : 1 ≤ crest := by trop []

omit [Scale] in
lemma peak_le : PressureLaw.peak 0.65 ≤ crest := by trop []

/-- Cover unit height costs in any given window of valuation radius r,
including the peaks that might contribute to smoothing there.
One can direct this budget to any charges dominated by it, by `redirect`. -/
lemma locker {m} (d : Dust m) (O : 𝓡) (r) (hw : PressureLaw.peak (-0.20) ≤ r) :
    ∃ w, Envelope 0 r w ∧ ∀ {R t y}, Active R t y → ‖t - O‖ ≤ r →
      height m y.col ≤ ‖w t‖ := by
  obtain ⟨f, n, p₀, u, center, total⟩ := base O ((Real.exp_pos _).trans_le hw)
  obtain ⟨g, ni, b, full, mass⟩ := d
  let P := cpowN (p.B 690 * 0.65)
  let w t := f t + P • g t
  have nP : ‖P‖ = PressureLaw.peak 0.65 := norm_cpowN _
  have pos t : 0 ≤ P • g t := mul_nonneg (cpowN_pos _).le (b t).1
  have nw t : ‖w t‖ = max ‖f t‖ (PressureLaw.peak 0.65 * ‖g t‖) := by
    unfold w; rw [norm_add_of_nonneg (p₀ t) (pos t), norm_smul, nP]
  have ngi := (NearlyInternalOn.const P).smul ni
  refine ⟨w, ⟨(n.add ngi).onSet,
    fun t _ => add_nonneg (p₀ t) (pos t), fun t _ => norm_nonneg _, ?_, ?_⟩, ?_⟩
  · intro t _
    rw [nw]
    have un := (norm_mono (b t).1 (b t).2).trans_eq norm_one
    exact max_le ((u t).trans crest_big)
      ((mul_le_of_le_one_right (Real.exp_nonneg _) un).trans peak_le)
  · intro s _ t _
    unfold w
    rw [intervalIntegral_add n.onSet ngi.onSet, intervalIntegral_smul ni.onSet]
    refine um_add (le_min (total s t) ?_) ?_
    · apply le_max_of_le_left
      simpa using norm_intervalIntegral_le (a := s) (b := t) n.onSet (fun x _ => u x)
    · rw [norm_smul, nP]
      apply le_trans _ (le_min hw (le_max_right ..))
      trop [mass s t]
  · intro R t y act fit
    rw [nw]
    by_cases hy : y.col ∈ m
    · rw [height_of_mem hy, full _ hy t (act.gap.trans (by trop [])), norm_one, mul_one]
      exact le_max_right ..
    · rw [height_of_notMem hy, center t fit]
      exact le_max_left ..

lemma locker_one {m} (d : Dust m) :
    ∃ w, Envelope 0 1 w ∧ ∀ {R t y}, t ∈ duration → Active R t y → height m y.col ≤ ‖w t‖ := by
  obtain ⟨w, e, pay⟩ := locker d 0 1 (by trop [])
  exact ⟨w, e, fun ht hy => pay hy (by rw [sub_zero]; exact duration_norm ht)⟩

/-- The basic recipe for funded comparison fields at ordinary price. -/
lemma trimSmooth_funded {m} (d : Dust m) {a : Fields} (h : ∀ y, ‖a y‖ ≤ height m y.col) (r) :
    Funded (trimSmooth r a) 1 := by
  obtain ⟨w, e, pay⟩ := locker_one d
  exact ⟨w, redirect e fun t ht =>
    trimSmooth_norm (norm_nonneg _) fun y hy _ => (h y).trans (pay ht hy)⟩

/-- Velocity is small near own tags by mask separation and locality. -/
lemma tag_cool {m : Set 𝓡} (sep : ∀ x ∈ m, ¬ PressureLaw.Tag x (PressureLaw.peak (-0.96)))
    {a : Fields} (h : ∀ y, ‖a y‖ ≤ height m y.col) (r) :
    Cool (trimSmooth r a) := by
  rintro t ⟨i, hi, pos, tag⟩
  refine trimSmooth_norm zero_le_one (fun y hy _ => (h y).trans (height_of_notMem ?_).le)
  intro mem
  refine sep _ mem ⟨i, hi, pos, ?_⟩
  exact um_trans ((um_symm hy.gap).trans (by trop [])) (tag.trans (by trop []))

/-! ## Fire probes -/

lemma flare_source {a} (f : Flare a) : Source 1 Age.last a :=
  ⟨Hyper.slow_one.moderate, Age.slow_last.moderate, f.off,
   MCad.norm_le fun y => (f.bound y).trans ((height_le ..).trans peak_le)⟩

lemma short_window {n} (hn : p.K 569 ≤ n) {y} (hy : y ∈ Age.window n) :
    ‖y.col - (Age.start n).col‖ ≤ cheapFire := by
  have md n := (Age.slow_start n).moderate
  refine (col_step ((md n).col_mem_uIcc (md (n + 1))
    (Icc_subset_uIcc (Ico_subset_Icc_self hy)))).trans ?_
  rw [width_age]
  trop [factor_cost hn]

lemma fire {a} (f : Flare a) : ∃ b, Fire a b 1 :=
  ⟨_, (flare_source f).ticket,
    tag_cool (fun _ => not_tag_maskS) f.bound _, trimSmooth_funded dust_maskS f.bound _⟩

/-- For short singular probes, apply the narrow-window version of the locker. -/
lemma quick {a} (f : Flare a) (sh : ShortFlare a) : ∃ b, Fire a b cheapFire := by
  obtain ⟨n, hn, off⟩ := sh
  obtain ⟨w, e, pay⟩ := locker dust_maskS (Age.start n).col cheapFire (by trop [])
  refine ⟨_, (flare_source f).ticket, tag_cool (fun _ => not_tag_maskS) f.bound _,
    w, redirect e (fun t _ => trimSmooth_norm (norm_nonneg _) fun y hy nz => ?_)⟩
  have win : y ∈ Age.window n := not_not.mp (fun h => nz (off h))
  exact (f.bound y).trans (pay hy (um_trans (hy.gap.trans (by trop [])) (short_window hn win)))

end

/-! ## Late probes

First cut and amplify, then smooth. After cutting we know the weighted
price with depth alone; in particular it will no longer be necessary
to mention the larger G-weight jump. Antitonicity of the depth factor
transfers the coverage to the smoothed probe (this is why we used a
causal filter).
-/

open Tests

section
variable [Cuts] [Weight]

/-- An amplified input, paid for after depth weighting. -/
structure Sheet (l r : Tm) (C : Tm → ℝ) (a : Fields) : Prop where
  left : ti ≤ l
  right : r ≤ Tests.right
  src : Source l r a
  paid : ∀ y ∈ Ico l r, R13 y * ‖a y‖ ≤ C y

variable [Weight.OK] {l r : Tm} {C : Tm → ℝ} {a : Fields} {D : 𝓡 → ℝ}

lemma sheet_cut {z : 𝓡} (lm : l.Moderate) (rm : r.Moderate)
    (hl : ti ≤ l) (hr : r ≤ right) (cap : ∀ y, C y ≤ crest)
    (pay : ∀ y ∈ Ico l r, G y * ‖a y‖ ≤ C y)
    (exchange : ∀ y ∈ Ico l r, G y = ‖z‖ * R13 y) :
    Sheet l r C (z • MCad.segment l r a) := by
  let b := z • MCad.segment l r a
  have val y (hy : y ∈ Ico l r) : R13 y * ‖b y‖ ≤ C y := by
    unfold b
    rw [MCad.smul_apply, MCad.segment_apply, ite_eq_left hy, norm_smul, ← mul_assoc,
      mul_comm (R13 y), ← exchange y hy]
    exact pay y hy
  have off y (hy : y ∉ Ico l r) : b y = 0 := by
    unfold b
    rw [MCad.smul_apply, MCad.segment_apply, ite_eq_right hy, smul_zero]
  have nrm : ‖b‖ ≤ crest := MCad.norm_le fun y => by
    by_cases hy : y ∈ Ico l r
    · exact (le_mul_of_one_le_left (norm_nonneg _) (Weight.OK.depth_lo y)).trans
        ((val y hy).trans (cap y))
    · rw [off y hy, norm_zero]
      exact Real.exp_nonneg _
  exact ⟨hl, hr, ⟨lm, rm, fun _ => off _, nrm⟩, val⟩

/-- Pay the weighted smoothed velocity by covering all active samples. -/
lemma Sheet.claim (h : Sheet l r C a) (d : Depth D) {t : 𝓡} {M : ℝ} (pos : 0 ≤ M)
    (pay : ∀ y, Active (trimEnd r) t y → C y ≤ M) :
    D t * ‖trimSmooth r a t‖ ≤ M := by
  by_cases ht : trimSmooth r a t = 0
  · rw [ht, norm_zero, mul_zero]
    exact pos
  obtain ⟨x, in_x, hx⟩ := h.src.inside ht
  have lo := h.left.trans in_x.1
  have dx := d x ⟨lo, in_x.2.le.trans h.right⟩
  rw [hx.col] at dx
  have px := zero_lt_one.trans_le (Weight.OK.depth_lo x)
  rw [dx, mul_comm, ← le_div_iff₀ px]
  refine trimSmooth_norm (div_nonneg pos px.le) fun y hy nz => ?_
  rw [le_div_iff₀ px, mul_comm]
  have in_y := h.src.band nz
  have ry := Weight.OK.depth_anti (h.left.trans in_y.1) lo
    (hy.moderate.represents.lt hx hy.early).le
  exact (mul_le_mul_of_nonneg_right ry (norm_nonneg _)).trans
    ((h.paid y in_y).trans (pay y hy))

lemma Sheet.sewn [HarmonicTransfer.FarApart] (h : Sheet l r 1 a) (d : Depth D) :
    ∃ b, Sewn D l r a b :=
  ⟨_, h.src.ticket, fun _ => h.claim d zero_le_one (fun _ _ => le_rfl)⟩

variable [Cuts.OK]

lemma sheet_sleeve (cap : ∀ y, C y ≤ crest)
    (pay : ∀ y ∈ Ico tv right, G y * ‖a y‖ ≤ C y) :
    Sheet tv right C (sleeve a) := by
  apply sheet_cut moderate_tv moderate_right ti_lt_tv.le le_rfl cap pay
  intro y hy; rw [norm_cpowN]
  exact Weight.OK.late hy.1 (hy.2.trans right_lt).le

variable [HarmonicTransfer.FarApart]

lemma sun (h : Star a) : AssayBounds.Sun a := by
  refine ⟨h.off, h.bound, h.pin, fun _ d => Sheet.sewn ?_ d, fun _ d => Sheet.sewn ?_ d⟩
  · apply sheet_cut moderate_ti moderate_tv le_rfl tv_right.le
      (fun _ => crest_big) (fun y _ => h.bound y)
    intro y hy; rw [norm_cpowN]
    exact Weight.OK.curb hy.1 hy.2
  · exact sheet_sleeve (fun _ => crest_big) (fun y _ => h.bound y)

lemma wash (h : Swell a) : Washed a := by
  have cap y := (kHeight_le y).trans peak_le
  have sheet : Sheet tv right kHeight (sleeve a) := by
    have ll : left ≤ tv := le_trans (by unfold left; norm_num) tv_lower.le
    exact sheet_sleeve cap fun y hy => h.bound y ⟨ll.trans hy.1, hy.2⟩
  obtain ⟨w, e, pay⟩ := locker_one dust_maskK
  exact ⟨h.off, fun _ d => ⟨_, sheet.src.ticket,
    w, redirect e fun _ ht => sheet.claim d (norm_nonneg _) fun _ => pay ht⟩⟩

end

/-! ## Restoration -/

variable {l r : Tm} {a : Fields} {b : Proxy}

/-- Making a change within the primitive tolerance, even pointwise. -/
lemma retouch {c} (bill : Ticket l r a b)
    (cheap : ∀ t, ‖c t‖ ≤ ‖b t‖) (f : Fine c)
    (dc : ∀ t, ‖b t - c t‖ ≤ voucher) :
    Ticket l r a c := by
  have pack : Packed l r c := fun t ht => norm_le_zero_iff.mp <|
    (cheap t).trans (norm_le_zero_iff.mpr (bill.packed ht))
  refine ⟨bill.off, pack, bill.norm, fun t => (cheap t).trans (bill.bound t), f,
    fun s hs t ht => um_trans (bill.match_intervalIntegral s hs t ht) ?_⟩
  have u := bill.fine.reg.ni.mono (subset_univ (uIcc s t))
  have v := f.reg.ni.mono (subset_univ (uIcc s t))
  rw [← intervalIntegral_sub u v]
  exact norm_intervalIntegral_le_short (u.sub v)
    (um_sub (duration_norm ht) (duration_norm hs)) fun _ _ => dc _

section
variable [HarmCol]

/-- Subtracting this constant implements restoration. -/
def pin (x : AsymptoticVector3) : FieldsAt →ₗ[𝓡] FieldsAt :=
  ((VJet.cconstant (p.K 1070)).comp (VJet.cevalL (HarmonicTransfer.Rc⁻¹ • x))).toLinearMap

lemma eval_lip (v : FieldsAt) {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖VJet.ceval v y - VJet.ceval v x‖ ≤ ‖y - x‖ * ‖v‖ :=
  ((VJet.regular_ceval_at_jetNorm v).mono (subset_univ _)).lip_unit
    (um_box_isOpen zero_lt_one) (fun _ ht => seg_box hx hy ht)
    (fun _ => VJet.cjet_ceval_unit v)

variable [Anchor] [Anchor.Afford] [HarmonicTransfer.FarApart]

/-- Anchored at s ⇒ small cost at a nearby t. -/
lemma pin_fee {v} {s t : 𝓡} (hv : ‖v‖ ≤ crest)
    (hs : s ∈ strip) (ht : t ∈ strip) (gap : ‖t - s‖ ≤ ‖grain‖)
    (h : evalWide v (Anchor.p s) = 0) :
    ‖pin (Anchor.p t) v‖ ≤ voucher := by
  apply (shrinks_norm (VJet.norm_cconstant _) (evalWide v (Anchor.p t))).trans
  rw [← sub_zero (evalWide v _), ← h]
  apply (eval_lip v _ _).trans
  · rw [← smul_sub]
    trop [hv, Anchor.Afford.lip _ hs _ ht, gap]
  · trop [Anchor.Afford.width _ hs]
  · trop [Anchor.Afford.width _ ht]

lemma air (wing : Wing a) : ∃ b, Air a b := by
  have h : Source fall Age.last a :=
    ⟨moderate_fall, Age.slow_last.moderate, wing.off,
      MCad.norm_le fun y => (wing.bound y).trans ((kHeight_le _).trans peak_le)⟩
  have band : Ico fall Age.last ⊆ stamp :=
    Ico_subset_Ico_left (le_trans (by norm_num) fall_gt.le)
  let b := trimSmooth Age.last a
  let c t := rinse (Anchor.p t) (b t)
  have in_b t (ht : b t ≠ 0) : t ∈ strip := by
    obtain ⟨x, hx, xt⟩ := h.inside ht
    exact xt.col ▸ View.on_strip (band hx)
  -- Restoration: no cost on values, and small change by moving-anchor estimate.
  have change_fee t : ‖c t‖ ≤ ‖b t‖ ∧ ‖b t - c t‖ ≤ voucher := by
    by_cases hz : b t = 0
    · dsimp only [c]
      rw [hz, rinse_zero, sub_self, norm_zero]
      exact ⟨le_rfl, Real.exp_nonneg _⟩
    have ht := in_b t hz
    refine ⟨norm_rinse (by trop [Anchor.Afford.width _ ht]) _, ?_⟩
    change ‖b t - (b t - pin (Anchor.p t) (b t))‖ ≤ _
    rw [sub_sub_cancel]
    apply smooth_map_norm (end_nonneg _) (ILinear.linear _) (Real.exp_nonneg _)
    intro y hy nz
    have hs := band (h.band nz)
    exact pin_fee ((a.norm_apply_le _).trans h.norm) (View.on_strip hs) ht
      hy.gap (wing.anchor y hs)
  have cheap t := (change_fee t).1
  obtain ⟨w, e⟩ := trimSmooth_funded dust_maskK wing.bound Age.last
  have cool := tag_cool (fun _ => not_tag_maskK) wing.bound Age.last
  refine ⟨c, retouch h.ticket cheap ?_ (fun t => (change_fee t).2),
    fun t => evalWide_rinse _ _,
    fun t tag => (cheap t).trans (cool t tag), w,
    redirect e fun t ht => (cheap t).trans (e.pays t ht)⟩
  obtain ⟨r, hr, j⟩ := Anchor.Afford.jet_some
  exact h.ticket.fine.rinse Anchor.Afford.regular_p ⟨r, hr, _, j⟩
    (fun t ht => not_not.mp (fun hz => ht (in_b t hz))) OpenRep.univ
    kSet_Icc.cSet.openRep_compl (subset_univ _)

end

/-! ## Cancelling test

Right endpoints leave room: the witness ends by 0.30 minus
three margins, we certify a ticket up to `tail` (minus two),
all still within the test interval (to minus one).
Thus right-end trimming of the filter cannot hurt the cancellation.
-/

lemma tail_formula : tail.ProjectsTo (0.30 - 2 * cpowN (-p.S 208)) :=
  (Hyper.projectsTo_ofScientific ..).sub ((Hyper.projectsTo_ofNat 2).mul rep_margin)

lemma end_formula : lateEnd.ProjectsTo (0.30 - 3 * cpowN (-p.S 208)) :=
  (Hyper.projectsTo_ofScientific ..).sub ((Hyper.projectsTo_ofNat 3).mul rep_margin)

variable [HarmonicTransfer.FarApart]

lemma tail_room : lateEnd.col < trimEnd tail := by
  have fee : 6 * grain < cpowN (-p.S 208) := by
    by_contra! h
    trop [norm_mono (cpowN_pos _).le h]
  apply lt_of_lt_of_le _ (le_max_right ..)
  rw [tail_formula.col, end_formula.col]
  linarith only [fee]

variable [Cuts] [Cuts.OK]

lemma spraying (w : Witness lateStart lateEnd 1 a)
    (h : ∀ y : Tm, ‖a y‖ ≤ kHeight y) : ∃ b, Spray tb a b := by
  obtain ⟨f, e, off, prim, hi⟩ := w.ordinary (fun _ => zero_lt_one)
  subst a
  have include_band : Icc lateStart lateEnd ⊆ Ico tb tail :=
    fun _ hy =>
    ⟨(show tb ≤ lateStart by unfold lateStart; linarith [margin_pos]).trans hy.1,
     hy.2.trans_lt (by unfold lateEnd tail; linarith [margin_pos])⟩
  simp only [Pi.one_apply, one_mul, neg_mul] at hi
  have bd n y : ‖f n y‖ ≤ crest := by
    cases n with
    | zero => exact (h y).trans ((kHeight_le _).trans peak_le)
    | succ n =>
      exact (hi n y).trans ((Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (p.S_pos _).le (Nat.cast_nonneg _)))).trans crest_big)
  have src n : Source tb tail (f n) :=
    ⟨moderate_tb, tail_formula.moderate,
      fun _ hy => off n _ (fun h => hy (include_band h)), MCad.norm_le (bd n)⟩
  refine ⟨_, (src 0).ticket, (fun n => trimSmooth tail (f n)),
    ⟨(fun _ => fine_smooth ..), (fun n => (src n).packed), ?_, ?_,
     trimSmooth_funded dust_maskK h tail⟩, rfl⟩
  · intro n
    refine prim_smooth (fun y hy => prim n y hy.1) (fun y hy he => off _ _ (fun bad => ?_))
    exact tail_room.not_ge (he.symm.trans_le (hy.1.col_le end_formula.moderate bad.2))
  · exact fun n _ => trimSmooth_norm (Real.exp_nonneg _) fun y _ _ => hi n y

end StableCascade.AssayBounds.Assay

namespace StableCascade.AssayBounds
open Analysis.AsymptoticField FrameRegistration Tests

public theorem muster [HarmCol] :
    WStep (HarmonicTransfer.FarApart Anchor.Afford Cuts.OK Weight.OK) (: Deck) := by
  filter_upwards with p
  intros
  exact ⟨Assay.fire, Assay.quick, Assay.air, Assay.sun, Assay.wash, Assay.spraying⟩

end StableCascade.AssayBounds

end

end OAI.MathematicalPhysics.NavierStokes
