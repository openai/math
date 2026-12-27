module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Tails

/-!
# The thermocline

Where a roll has both tails at a given threshold — a step — the
macroscopic object peels to cold and hot. Thus it is pure. More
generally a cool tail gives length at most the step length; a
warm one at least. To compare e.g. a step and a roll with a warm
tail, note their lower comparison output still has warm tail; thus
the meet must have full step length.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Roll

variable {I : Type} {e : Macro I} {J K : Span}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {x y : e.Roll J α} {z : e.Roll J β} {h h' : I → ℝ}


section
variable (x)
variable {A B C : Strip (I × ℕ) α}

lemma len_split (s : e.full.Split A B C) :
    (x.peek B).len + (x.peek C).len = (x.peek A).len := by
  simpa only [digits_peek x s.low.fits, digits_peek x s.high.fits] using
    (x.peek A).len_split s

lemma pure_split (s : e.full.Split A B C)
    (l : (x.peek B).Pure J.lo J.hi) (u : (x.peek C).Pure J.lo J.hi) :
    (x.peek A).Pure J.lo J.hi := by
  rw [← digits_peek x s.low.fits, Obj.digits_low _ s.low] at l
  rw [← digits_peek x s.high.fits, Obj.digits_high _ s.high] at u
  exact Obj.Pure.ses s.ses (x.caps_peek A) u l

end

private lemma lower_cut (b : Band) (k : ℤ) :
    (b.lower k).lo = (b.lower k).hi ∨ ((b.lower k).hi : ℝ) ≤ k := by
  norm_cast
  rw [Band.lower_lo, Band.lower_hi]
  omega

private lemma upper_cut (b : Band) (k : ℤ) :
    (b.upper k).lo = (b.upper k).hi ∨ (k : ℝ) ≤ (b.upper k).lo := by
  norm_cast
  rw [Band.upper_hi, Band.upper_lo]
  have := b.le
  omega

theorem step_pure_peek (hc : x.Cool h) (hw : x.Warm h) (A : Strip (I × ℕ) α) :
    (x.peek A).Pure J.lo J.hi := by
  have c : x.Cool (fun i => (⌊h i⌋ : ℝ)) := hc.mono (Eventually.of_forall fun i => Int.floor_le _)
  have w : x.Warm (fun i => (⌊h i⌋ : ℝ)) :=
    hw.retarget (d := 1) (Eventually.of_forall fun i => (Int.lt_floor_add_one _).le)
  apply x.pure_split (e.full.split_strip A (fun j _ => ⌊h j.1⌋))
  · rw [c.peek' (Eventually.of_forall fun _ _ => lower_cut ..)]
    exact Obj.pure_anchor_lo J.le
  · rw [w.peek' (Eventually.of_forall fun _ _ => upper_cut ..)]
    exact Obj.pure_anchor_hi J.le

theorem step_pure (hc : x.Cool h) (hw : x.Warm h) :
    x.full.Pure J.lo J.hi :=
  step_pure_peek hc hw _

private abbrev L (I α : Type) : Strip (I × ℕ) α := fun j _ => (Band.symm j.2).lower 0
private abbrev H (I α : Type) : Strip (I × ℕ) α := fun j _ => (Band.symm j.2).upper 0

private lemma len_balance (x : e.Roll J α) :
    (x.peek (L I α)).len + (x.peek (H I α)).len =
      x.len + ((e.full.anchor (L I α).L J.lo).len + (e.full.anchor (H I α).L J.hi).len) := by
  have s : e.full.Split (film I α) (L I α) (H I α) :=
    e.full.split_strip _ (fun _ _ => 0)
  rw [x.len_split s, ← full, len_full]
  congr 1
  have span (b : ℕ → Band) := e.full.span_band α (fun j => b j.2)
  rw [Obj.len_anchor, Obj.len_anchor, span (fun n => (Band.symm n).lower 0),
    span (fun n => (Band.symm n).upper 0)]
  dscale
  refine Eventually.of_forall fun j => ?_
  simp [Span.baseLen, film, window, finsum_eq_sum_of_fintype]
  ring

lemma Cool.len_nonpos (hc : x.Cool 0) : x.len ≤ 0 := by
  have l : x.peek (L I α) = _ := hc.peek (by simp [L])
  dlinarith [len_balance x, congrArg Obj.len l, Obj.len_mono (x.caps_peek (H I α)).hi]

lemma Warm.len_nonneg (hw : x.Warm 0) : 0 ≤ x.len := by
  have u : x.peek (H I α) = _ := hw.peek (by simp [H])
  dlinarith [len_balance x, congrArg Obj.len u, Obj.len_mono (x.caps_peek (L I α)).lo]

lemma len_dilate (x : e.Roll J α) (t : I → ℝ) :
    (x.dilate t).len = x.len - (J.width * Fintype.card α) • e.dense t := by
  dlinarith [x.len_full_dilate t, len_full_sub (x.dilate t) x]

lemma Cool.dilate_to (hc : x.Cool h) (h' : I → ℝ) :
    (x.dilate (fun i => Real.log 2 * (h' i - h i))).Cool h' := by
  simpa only [mul_div_cancel_left₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    add_sub_cancel] using hc.dilate (fun i => Real.log 2 * (h' i - h i))

lemma Warm.dilate_to (hw : x.Warm h) (h' : I → ℝ) :
    (x.dilate (fun i => Real.log 2 * (h' i - h i))).Warm h' := by
  simpa only [mul_div_cancel_left₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    add_sub_cancel] using hw.dilate (fun i => Real.log 2 * (h' i - h i))

lemma Cool.len_le (hc : x.Cool h) :
    x.len ≤ -((J.width * Fintype.card α * Real.log 2) • e.dense h) := by
  have l := (hc.dilate_to 0).len_nonpos
  rw [len_dilate, dense_smul] at l
  simp only [Pi.zero_apply, zero_sub, dense_neg] at l
  dlinarith [l]

lemma Warm.len_ge (hw : x.Warm h) :
    -((J.width * Fintype.card α * Real.log 2) • e.dense h) ≤ x.len := by
  have l := (hw.dilate_to 0).len_nonneg
  rw [len_dilate, dense_smul] at l
  simp only [Pi.zero_apply, zero_sub, dense_neg] at l
  dlinarith [l]

theorem step_len (hc : x.Cool h) (hw : x.Warm h) :
    x.len = -((J.width * Fintype.card α * Real.log 2) • e.dense h) :=
  le_antisymm hc.len_le hw.len_ge

theorem Cool.le (hx : x.Cool h) (hc : y.Cool h) (hw : y.Warm h) :
    x.full ≤ y.full := by
  rw [← sup_eq_right, ← full_high]
  symm
  apply eq_full_of_len (by rw [full_high]; exact le_sup_right)
  exact (hx.high hc).len_le.trans hw.len_ge

theorem Warm.ge (hx : x.Warm h) (hc : y.Cool h) (hw : y.Warm h) :
    y.full ≤ x.full := by
  rw [← inf_eq_right, ← full_low]
  apply eq_full_of_len (by rw [full_low]; exact inf_le_right)
  exact hc.len_le.trans (hx.low hw).len_ge

theorem step_eq (xc : x.Cool h) (xw : x.Warm h) (yc : y.Cool h) (yw : y.Warm h) :
    x.full = y.full :=
  le_antisymm (xc.le yc yw) (xw.ge yc yw)

/-- To compare a cool roll with a warm one it suffices to have a step
at an unrelated threshold. -/
theorem cool_le_warm {m : e.Roll J α} (hx : x.Cool h) (hy : y.Warm h)
    (mc : m.Cool h') (mw : m.Warm h') : x.full ≤ y.full :=
  (hx.le (mc.dilate_to h) (mw.dilate_to h)).trans (hy.ge (mc.dilate_to h) (mw.dilate_to h))

end BSD.Ad.Macro.Roll

end OAI.NumberTheory.BirchSwinnertonDyer
