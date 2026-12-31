module

public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Subdivision at a cut

As in P1 (slope subdivision), the profit can only increase on replacing
the full lattice by its associated graded at some cut. Equality for a
given cut throughout all rates is called tightness here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L) {a b : L} (ha : D a ≠ ⊥)

omit [CutOK L] in
theorem net_slice_add (h : a ≤ b) (hb : D b ≠ ⊥) (t : ℝ) (x : RankIcc h) :
    (D.slice h ha hb).net t x + D.net t a = D.net t x.val := by
  rw [net_slice, ← EReal.coe_toReal (D.net_ne_top t a) ((D.net_ne_bot t a).mpr ha),
    EReal.sub_add_cancel]

theorem net_low (t : ℝ) (x : RankIcc (bot_le (a := a))) :
    (D.low ha).net t x = D.net t x.val := by
  rw [net_slice, net_bot, sub_zero]

theorem net_le_low_add_high (t : ℝ) (x : L) :
    D.net t x ≤
      (D.low ha).net t (RankIcc.cut _ x) + (D.high ha).net t (RankIcc.cut _ x) := by
  rw [net_low, net_slice, RankIcc.val_cut, sup_bot_eq, RankIcc.val_cut, inf_top_eq]
  rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]
  have hfin := (D.net_ne_bot t a).mpr ha
  exact (EReal.le_sub_iff_add_le (.inl hfin) (.inl (D.net_ne_top t a))).mpr
    ((D.net_supermod t x a).trans_eq (add_comm ..))

theorem profit_le_low_add_high (t : ℝ) :
    D.profit t ≤ (D.low ha).profit t + (D.high ha).profit t := by
  apply D.profit_le
  intro x
  rw [EReal.coe_add]
  exact (D.net_le_low_add_high ha t x).trans
    (add_le_add (net_le_profit ..) (net_le_profit ..))

/-- Subdivision is lossless for profit. -/
structure Tight (a : L) : Prop where
  ne_bot : D a ≠ ⊥
  profit_eq (t : ℝ) : D.profit t = (D.low ne_bot).profit t + (D.high ne_bot).profit t

variable {D}

include ha in
theorem tight_of_net_le
    (h : ∀ t y z, y ≤ a → a ≤ z →
      D.net t y + D.net t z ≤ ↑(D.profit t) + D.net t a) : D.Tight a := by
  refine ⟨ha, fun t => (D.profit_le_low_add_high ha t).antisymm ?_⟩
  obtain ⟨y,hy⟩ := (D.low ha).exists_isOpt t
  obtain ⟨z,hz⟩ := (D.high ha).exists_isOpt t
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← hy, ← hz]
  have he := EReal.coe_toReal (D.net_ne_top t a) ((D.net_ne_bot t a).mpr ha)
  rw [← (EReal.addLECancellable_coe ((D.net t a).toReal)).add_le_add_iff_right, he,
    add_assoc, net_low, net_slice_add]
  exact h _ _ _ y.upper z.lower

theorem tight_bot (D : Degree L) : D.Tight ⊥ :=
  tight_of_net_le D.bot_ne_bot fun t y z hy _ => by
    rw [bot_unique hy, add_comm]
    exact add_le_add (D.net_le_profit t z) le_rfl

theorem tight_top (D : Degree L) : D.Tight ⊤ :=
  tight_of_net_le D.top_ne_bot fun t y z _ hz => by
    rw [top_unique hz]
    exact add_le_add (D.net_le_profit t y) le_rfl

variable {x : L} {t : ℝ}

theorem IsOpt.tight (h : D.IsOpt t x) : D.Tight x := by
  apply tight_of_net_le h.ne_bot
  intro s y z hy hz
  rcases le_total s t with hst | hts
  · have hy' := h.sup_gain s y
    rw [sup_eq_right.mpr hy] at hy'
    rw [add_comm]
    refine add_le_add (D.net_le_profit ..) ((le_add_of_nonneg_right ?_).trans hy')
    exact EReal.coe_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hst) (gap_nonneg ..))
  · have hz' := h.inf_gain s z
    rw [inf_eq_right.mpr hz] at hz'
    refine add_le_add (D.net_le_profit ..) ((le_add_of_nonneg_right ?_).trans hz')
    exact EReal.coe_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hts) (gap_nonneg ..))

theorem IsOpt.low_high (hx : D.IsOpt t x) (h : D.Tight a) :
    (D.low h.ne_bot).IsOpt t (RankIcc.cut _ x) ∧
    (D.high h.ne_bot).IsOpt t (RankIcc.cut _ x) := by
  have H := D.net_le_low_add_high h.ne_bot t x
  rw [hx, h.profit_eq, EReal.coe_add] at H
  constructor
  · refine (net_le_profit ..).antisymm ?_
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
      (H.trans (add_le_add le_rfl (net_le_profit ..)))
  · refine (net_le_profit ..).antisymm ?_
    exact (EReal.addLECancellable_coe _).add_le_add_iff_left.mp
      (H.trans (add_le_add (net_le_profit ..) le_rfl))

/-- Above a tight cut, meeting with the projected optimizer `x ⊔ a` improves net. -/
theorem IsOpt.le_inf_above (hx : D.IsOpt t x) (h : D.Tight a) {y} (hy : a ≤ y) :
    D.net t y ≤ D.net t (y ⊓ (x ⊔ a)) := by
  have H := (hx.low_high h).2.inf_gain t ⟨y,hy,le_top⟩
  rw [sub_self, zero_mul, EReal.coe_zero, add_zero] at H
  simpa only [net_slice_add, RankIcc.val_inf, RankIcc.val_cut, inf_top_eq] using
    (add_le_add H (le_refl (D.net t a)))

/-- Below a tight cut, joining with the projected optimizer `x ⊓ b` improves net. -/
theorem IsOpt.le_sup_below (hx : D.IsOpt t x) (h : D.Tight b) {y} (hy : y ≤ b) :
    D.net t y ≤ D.net t (y ⊔ (x ⊓ b)) := by
  simpa only [net_low, RankIcc.val_sup, RankIcc.val_cut, sup_bot_eq,
    sub_self, zero_mul, EReal.coe_zero, add_zero] using
    (hx.low_high h).1.sup_gain t ⟨y,bot_le,hy⟩

theorem IsOpt.slice (hx : D.IsOpt t x) (hab : a ≤ b)
    (ha : D.Tight a) (hb : D.Tight b) :
    (D.slice hab ha.ne_bot hb.ne_bot).IsOpt t (RankIcc.cut _ x) := by
  refine (net_le_profit ..).antisymm ?_
  rw [coe_profit]
  refine iSup_le fun y => ?_
  rw [net_slice, net_slice, RankIcc.val_cut]
  refine add_le_add ?_ le_rfl
  refine (hx.le_inf_above ha y.lower).trans ?_
  refine (hx.le_sup_below hb (inf_le_left.trans y.upper)).trans_eq ?_
  congr 1
  apply le_antisymm
  · refine sup_le ?_ le_sup_left
    rw [sup_comm (x ⊓ b), ← sup_inf_assoc_of_le _ hab, sup_comm a x]
    exact le_inf inf_le_right (inf_le_left.trans y.upper)
  · exact sup_le le_sup_right ((le_inf y.lower le_sup_right).trans le_sup_left)

theorem hn_slice (hab : a ≤ b) (ha : D.Tight a) (hb : D.Tight b) :
    (D.slice hab ha.ne_bot hb.ne_bot).hn = D.hn.slice hab :=
  by symm; exact IsHN.eq fun t => (D.opt_hn_ge t).slice hab ha hb

theorem hn_low (h : D.Tight a) :
    (D.low h.ne_bot).hn = D.hn.slice bot_le :=
  hn_slice _ D.tight_bot h

theorem hn_high (h : D.Tight a) :
    (D.high h.ne_bot).hn = D.hn.slice le_top :=
  hn_slice _ h D.tight_top

/-- Even at a non-tight cut: the low-slice HN lies below the induced score. -/
theorem hn_low_le :
    (D.low ha).hn ≤ D.hn.slice bot_le := by
  intro t
  let y := (D.low ha).hn.ge t
  change y.val ≤ D.hn.ge t ⊓ a ⊔ ⊥
  rw [sup_bot_eq]
  refine le_inf ?_ y.upper
  rw [Score.ge_eq]
  refine le_iInf₂ fun s hs => ?_
  let x := D.hn.ge s
  -- y optimizes below a, so net(y ∧ x) ≤ net(y).
  have hlow : D.net t (y.val ⊓ x) ≤ D.net t y.val := by
    have H := (D.low ha).net_le_profit t ⟨y.val ⊓ x,bot_le,inf_le_left.trans y.upper⟩
    rwa [← net_hn_ge, net_low, net_low] at H
  have hy : D.net t y.val = (D.low ha).profit t := by
    simpa only [net_low] using (D.low ha).net_hn_ge t
  have H := ((D.opt_hn_ge s).inf_gain t y.val).trans hlow
  rw [hy, ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_iff_nonpos_right] at H
  exact gap_nonpos.mp (nonpos_of_mul_nonpos_right H (sub_pos.mpr hs))

/-- Even at a non-tight cut: the high-slice HN lies above the induced score. -/
theorem le_hn_high :
    D.hn.slice le_top ≤ (D.high ha).hn := by
  rw [Score.le_iff_gt]
  intro t
  rw [Score.gt_slice]
  let y := (D.high ha).hn.gt t
  change D.hn.gt t ⊓ ⊤ ⊔ a ≤ y.val
  rw [inf_top_eq]
  refine sup_le (iSup₂_le fun s hs => ?_) y.lower
  let x := D.hn.ge s
  -- Apply global gain and subtract the slice base.
  let z : RankIcc (le_top (a := a)) := ⟨y.val ⊔ x, y.lower.trans le_sup_left, le_top⟩
  have h : (D.high ha).net t y + ↑((s-t)*gap x y.val) ≤ (D.high ha).net t z := by
    rw [net_slice, net_slice, sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
    exact add_le_add ((D.opt_hn_ge s).sup_gain t y.val) le_rfl
  have H := h.trans (net_le_profit ..)
  rw [show (D.high ha).net t y = _ from net_hn_gt ..,
    ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_iff_nonpos_right] at H
  exact gap_nonpos.mp (nonpos_of_mul_nonpos_right H (sub_pos.mpr hs))

end OAI.NumberTheory.Langlands.Degree
