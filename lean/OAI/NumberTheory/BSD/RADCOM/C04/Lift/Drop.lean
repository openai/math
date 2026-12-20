module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Cross
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Restrict

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology ENNReal

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

/-- Extra properties of a charge defined even on unbounded inputs. -/
structure IsWide (J : L → F L → ℝ) : Prop extends IsCharge J where
  bottom (f) : J ⊥ f = 0
  ge (x f) : pair (indic x) f ≤ J x f
  increasing {x y f g} : x ≤ y → f ≤ g → J y f - J x f ≤ J y g - J x g

/-- Scalar drop inequality at threshold t with rank multiplier r,
and additive error e (after rank multiplication). -/
def Drop (h : L → ℝ≥0∞) (J : L → F L → ℝ) (ω : ℝ) (f z P : F L) (t r e : ℝ) : Prop :=
  ∀ y, ∃ x ≤ y, (↑(h x) : EReal) +
    ↑(r * (pair (indic y) f + ω * J y z - (pair (indic x) f + ω * J x z)
      - pair (indic y) (P ⊓ anchor t) + t * len x) - e : ℝ) ≤ ↑(h y)

variable {h : L → ℝ≥0∞} {J : L → F L → ℝ} {ω : ℝ}
variable {f z P : F L} {t : ℝ}

theorem Drop.certificate (c : IsCharge J) (hh : h ⊤ = 0) (hω : 0 ≤ ω)
    {A B T : ℝ} (hf : f ≤ anchor A) (hz : InCap 0 B z) (hB : 0 ≤ B)
    (hT : A + ω * B ≤ T)
    (hlo : Drop h J ω f z P 0 1 0) (hhi : Drop h J ω f z P T 1 0) :
    Certificate h J ω f z P where
  upper y := by
    obtain ⟨x, _, g⟩ := hhi y
    refine le_trans ?_ ((le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)).trans g)
    rw [EReal.coe_le_coe_iff, sub_zero, one_mul]
    have bx : pair (indic x) f ≤ A * len x := by
      refine (pair_mono_right (ind_nonneg _) hf).trans ?_
      rw [pair_anchor, len_ind]
    have by' : pair (indic y) (P ⊓ anchor T) ≤ pair (indic y) P :=
      pair_mono_right (ind_nonneg _) inf_le_left
    linarith only [bx, by', mul_le_mul_of_nonneg_left (c.bound x (day hz) hB hz.2) hω,
      mul_le_mul_of_nonneg_right hT (len_nonneg x)]
  lower := by
    obtain ⟨x, _, g⟩ := hlo ⊤
    rw [sub_zero, one_mul, zero_mul, add_zero, anchor_zero, pair_top, pair_top,
      c.top (day hz), hh, EReal.coe_ennreal_zero] at g
    refine ⟨x, ?_⟩
    rw [← zero_add (↑(_ - _ : ℝ) : EReal)]
    refine le_trans ?_ (add_le_add g le_rfl)
    rw [add_assoc, ← EReal.coe_add]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by linarith only))

section Scale

/-- Change of score units (new = old divided by Λ). -/
def changeJ (J : L → F L → ℝ) (Λ : ℝ) (x : L) (f : F L) : ℝ :=
  J x (dil Λ f) / Λ

variable {Λ r : ℝ}

theorem changeJ_spike (J : L → F L → ℝ) (hΛ : 0 < Λ) (ht : 0 ≤ t) (x y : L) :
    changeJ J Λ x (spike t y) = J x (spike (Λ*t) y) / Λ := by
  rw [changeJ, spike, spike, dil_dil hΛ.le ht]

theorem IsWide.change (c : IsWide J) (hΛ : 0 < Λ) : IsWide (changeJ J Λ) where
  bot _ := by rw [changeJ, c.bottom, zero_div]
  top hf := by
    rw [changeJ, c.top (hf.dil _), len_dil hΛ.le, mul_div_cancel_left₀ _ hΛ.ne']
  scalar x ht := by
    rw [changeJ, dil_anchor hΛ.le, c.scalar x (mul_nonneg hΛ.le ht), mul_assoc, mul_div_cancel_left₀ _ hΛ.ne']
  incr h _ _ k := by
    unfold changeJ
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (c.increasing h (dil_mono _ k)) hΛ.le
  diag x ht := by
    rw [changeJ_spike _ hΛ ht.le, c.diag x (mul_pos hΛ ht), mul_assoc, mul_div_cancel_left₀ _ hΛ.ne']
  cap x _ hs hf hg h := by
    unfold changeJ
    rw [← sub_div, ← sub_div, dil_inf, dil_inf, dil_anchor hΛ.le]
    exact div_le_div_of_nonneg_right
      (c.cap x (mul_nonneg hΛ.le hs) (hf.dil _) (hg.dil _) (dil_mono _ h)) hΛ.le
  bottom _ := by rw [changeJ, c.bottom, zero_div]
  ge x f := by
    rw [changeJ, le_div_iff₀ hΛ, mul_comm, ← pair_dil_right hΛ.le]
    exact c.ge x _
  increasing h k := by
    unfold changeJ
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (c.increasing h (dil_mono _ k)) hΛ.le

theorem Drop.change (hΛ : 0 < Λ) (hr : 0 ≤ r) (d : Drop h J ω f z P (Λ*t) 1 0) :
    Drop (fun x => ENNReal.ofReal (r/Λ) * h x) (changeJ J Λ) ω
      (dil Λ⁻¹ f) (dil Λ⁻¹ z) (dil Λ⁻¹ P) t r 0 := by
  intro y
  obtain ⟨x,hxy,k⟩ := d y
  refine ⟨x,hxy,?_⟩
  have nn := div_nonneg hr hΛ.le
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_ofReal, max_eq_left nn]
  rw [one_mul, sub_zero] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (EReal.coe_nonneg.mpr nn))
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr nn) (by simp),
    ← EReal.coe_mul]
  have hi := (inv_pos.mpr hΛ).le
  have e : dil Λ⁻¹ P ⊓ anchor t = dil Λ⁻¹ (P ⊓ anchor (Λ*t)) := by
    rw [dil_inf, dil_anchor hi, inv_mul_cancel_left₀ hΛ.ne']
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
  rw [e, pair_dil_right hi, pair_dil_right hi, pair_dil_right hi,
    changeJ, changeJ, dil_inv_dil hΛ, sub_zero]
  field_simp

end Scale

variable {C : L}

/-- Extend a nonnegative bounded flag below C by zero. -/
def unroll (C : L) (w : F (Set.Iic C)) : F L :=
  assemble (F L) fun t => if t ≤ 0 then ⊤ else (cut w t).val

section Unroll
variable {w v : F (Set.Iic C)}

theorem cut_unroll (hw : Day w) (t : ℝ) :
    cut (unroll C w) t = if t ≤ 0 then ⊤ else (cut w t).val := by
  obtain ⟨b,hb,h⟩ := hw.bound
  rw [unroll, cut_assemble]
  refine isFil_bounded (X := F L) _ ?_ ?_ 0 b (fun _ hs => ite_eq_left hs) ?_
  · intro s t hst
    dsimp only
    by_cases hs : s ≤ 0
    · rw [ite_eq_left hs]; exact le_top
    rw [ite_eq_right hs, ite_eq_right (fun h => hs (hst.trans h))]
    exact antitone_cut w hst
  · intro s
    by_cases hs : s ≤ 0
    · refine continuousWithinAt_const.congr (fun t ht => ite_eq_left (le_trans ht hs)) (ite_eq_left hs)
    · have hh : ContinuousWithinAt (fun t => (cut w t).val) _ s :=
        continuous_subtype_val.continuousAt.comp_continuousWithinAt (cut_left w s)
      refine hh.congr_of_eventuallyEq ?_ (ite_eq_right hs)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge hs))] with t ht
      exact ite_eq_right (not_le.mpr ht)
  · intro t ht
    rw [ite_eq_right (hb.trans ht).not_ge, le_anchor_iff.mp h t ht]
    rfl

theorem unroll_mono (hw : Day w) (hv : Day v) (h : w ≤ v) :
    unroll C w ≤ unroll C v := by
  refine le_iff_cut.mpr fun t => ?_
  rw [cut_unroll hw, cut_unroll hv]
  split
  · exact le_rfl
  · exact cut_mono h t

theorem unroll_spike (x : Set.Iic C) (t : ℝ) :
    unroll C (spike t x) = spike t x.val := by
  refine cut_ext fun s => ?_
  rw [cut_unroll (day_spike ..), spike, spike, indic, indic, cut_dil_ind, cut_dil_ind]
  split_ifs <;> rfl

theorem unroll_anchor (C : L) (ht : 0 ≤ t) :
    unroll C (anchor t) = spike t C := by
  rw [← spike_top ht, unroll_spike]
  rfl

theorem day_unroll (hw : Day w) : Day (unroll C w) := by
  obtain ⟨b,hb,h⟩ := hw.bound
  refine day (t := b) ⟨anchor_le_iff.mpr ?_, (unroll_mono hw (.anchor hb.le) h).trans ?_⟩
  · rw [cut_unroll hw, ite_eq_left le_rfl]
  · rw [unroll_anchor C hb.le]
    exact spike_le hb.le _

theorem unroll_support (hw : Day w) : strictCut (unroll C w) 0 ≤ C := by
  refine iSup₂_le fun s hs => ?_
  rw [cut_unroll hw, ite_eq_right hs.not_ge]
  exact (cut w s).property

theorem restr_unroll (hw : Day w) : restr C (unroll C w) = w := by
  refine cut_ext fun s => Subtype.ext ?_
  rw [coe_cut_restr, cut_unroll hw]
  split
  next hs =>
    rw [inf_top_eq, anchor_le_iff.mp ((anchor_nonpos hs).trans hw.nn)]
    rfl
  next => exact inf_eq_right.mpr (cut w s).property

theorem len_unroll (hw : Day w) : len (unroll C w) = len w := by
  rw [← pair_full (day_unroll hw) (unroll_support hw), indic, ← len_restr, restr_unroll hw]

theorem unroll_cap (hw : Day w) (ht : 0 ≤ t) :
    unroll C (w ⊓ anchor t) = unroll C w ⊓ anchor t := by
  refine cut_ext fun s => ?_
  rw [cut_unroll (hw.inf (.anchor ht)), cut_inf, cut_inf, cut_unroll hw, cut_anchor, cut_anchor]
  by_cases h : s ≤ t
  · rw [ite_eq_left h, ite_eq_left h, inf_top_eq, inf_top_eq]
  · rw [ite_eq_right h, ite_eq_right h, inf_bot_eq, inf_bot_eq,
      ite_eq_right (fun h' => h (le_trans h' ht))]
    rfl

end Unroll

/-- Restrict a charge to a cut. -/
def subJ (J : L → F L → ℝ) (C : L) (x : Set.Iic C) (w : F (Set.Iic C)) : ℝ :=
  J x (unroll C w)

theorem IsCharge.sub (c : IsCharge J) (C : L) : IsCharge (subJ J C) where
  bot hw := c.bot (day_unroll hw)
  top hw := (c.full_support (day_unroll hw) (unroll_support hw)).trans (len_unroll hw)
  scalar {t} x ht := by
    rw [subJ, unroll_anchor C ht]
    rcases ht.eq_or_lt with rfl | ht
    · rw [spike, dil_zero_left, c.zero, zero_mul]
    exact c.comparable x.property ht
  incr h hw hv k := c.incr h (day_unroll hw) (day_unroll hv) (unroll_mono hw hv k)
  diag x ht := by
    rw [subJ, unroll_spike]
    exact c.diag _ ht
  cap x _ hs hw hv k := by
    unfold subJ
    rw [unroll_cap hw hs, unroll_cap hv hs]
    exact c.cap _ hs (day_unroll hw) (day_unroll hv) (unroll_mono hw hv k)

theorem pair_restr (x : Set.Iic C) (f : F L) :
    pair (indic x) (restr C f) = pair (indic x.val) f := by
  rw [indic, indic, ← len_restr, ← len_restr]
  apply len_eq_of_strictCut
  rw [len_strictCut_eq_iff]
  intro s
  simp only [cut_restr]
  change len (x.val ⊓ (C ⊓ cut f s)) = len (x.val ⊓ cut f s)
  rw [← inf_assoc, inf_eq_left.mpr x.property]

private theorem clip_le (f : F L) (a b : ℝ) : clip f a b ≤ anchor a ⊔ f :=
  sup_le (inf_le_left.trans le_sup_right) le_sup_left

private theorem generic_error {x y : L} (h : x ≤ y) (f : F L) (a b : ℝ) :
    pair (indic y) (clip f a b) - pair (indic x) (clip f a b) ≤
      pair (indic y) f - pair (indic x) f + gap (anchor a) f := by
  refine (pair_mono_diff (ind_mono h) (clip_le f a b)).trans ?_
  rw [gap_eq_sup]
  have k : f ≤ anchor a ⊔ f := le_sup_right
  linarith only [pair_deficit y k, pair_mono_right (ind_nonneg (X := F L) x) k]

private theorem IsWide.error (c : IsWide J) {x y : Set.Iic C} (h : x ≤ y)
    (z : F L) {B : ℝ} (hB : 0 ≤ B) :
    subJ J C y (clip (restr C z) 0 B) - subJ J C x (clip (restr C z) 0 B) ≤
      J y z - J x z + gap (anchor 0) (restr C z) := by
  let w := clip (restr C z) 0 B
  let u := unroll C w
  have hw : Day w := day (inCap_clip _ hB)
  have hr : restr C u = w := restr_unroll hw
  have k : J C u - J C (u ⊓ z) ≤ gap (anchor 0) (restr C z) := by
    have eq : J C u = len w :=
      (c.toIsCharge.full_support (day_unroll hw) (unroll_support hw)).trans (len_unroll hw)
    rw [eq]
    refine (sub_le_sub_left (c.ge _ _) _).trans ?_
    rw [indic, ← len_restr, restr_inf, hr, ← gap_eq]
    refine (gap_mono_left (clip_le (restr C z) 0 B) _).trans ?_
    rw [gap_eq_sup, gap_eq_sup, sup_assoc, sup_idem]
  change J y u - J x u ≤ _
  have le₁ : u ⊓ z ≤ u := inf_le_left
  have le₂ : u ⊓ z ≤ z := inf_le_right
  have a := c.increasing (show ⊥ ≤ x.val from bot_le) le₁
  rw [c.bottom, c.bottom] at a
  linarith only [k, a, c.increasing (show x.val ≤ y.val from h) le₂, c.increasing y.property le₁]

theorem Drop.roll {r : ℝ} (d : Drop h J ω f z P t r 0) (c : IsWide J)
    (C : L) (hr : 0 ≤ r) (hω : 0 ≤ ω) (A : ℝ) {B T : ℝ} (hB : 0 ≤ B) (ht : t ≤ T) :
    Drop (fun x => h x.val) (subJ J C) ω
      (clip (restr C f) (-A) A) (clip (restr C z) 0 B) (clip (restr C P) (-T) T) t r
      (r * (gap (anchor (-A)) (restr C f) + ω * gap (anchor 0) (restr C z))) := by
  intro y
  obtain ⟨a,ha,k⟩ := d y
  let x : Set.Iic C := ⟨a, ha.trans y.property⟩
  refine ⟨x,ha,?_⟩
  rw [sub_zero] at k
  refine (add_le_add (le_refl (↑(h a) : EReal)) (EReal.coe_le_coe_iff.mpr ?_)).trans k
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hr
  have p : pair (indic y.val) (P ⊓ anchor t) ≤
      pair (indic y) (clip (restr C P) (-T) T ⊓ anchor t) := by
    rw [← pair_restr, restr_inf, restr_anchor]
    exact pair_mono_right (ind_nonneg _) (le_inf
      ((inf_le_inf le_rfl (anchor_mono ht)).trans le_sup_left) inf_le_right)
  have g := generic_error (show x ≤ y from ha) (restr C f) (-A) A
  rw [pair_restr, pair_restr] at g
  rw [show len x = len a from rfl]
  linarith only [p, g, mul_le_mul_of_nonneg_left (c.error (show x ≤ y from ha) z hB) hω]

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
