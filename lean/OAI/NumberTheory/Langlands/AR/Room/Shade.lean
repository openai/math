module

public import OAI.NumberTheory.Langlands.AR.Shutter
public import OAI.NumberTheory.Langlands.AR.Room.Prism
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Moving a tilted cut

A point Z of a room, lying in the rectangle for U at the origin, can
be used to give cuts within bigger rectangle segments: translate by d,
then intersect with the rectangle. This construction is useful for
transporting collision laws. In particular:

* Bounds in terms of a subrectangle and a constant in the origin
  picture naturally give bounds in terms of that subrectangle and
  the (shifted) constant inside U (`Day.lower`, `Day.upper`).
* Difference of lengths for two moving cuts only depends on the
  difference of d. Likewise when intersected with a fixed
  subrectangle (`Day.increment`).
* Restoring the mask up to d by joining with the initial segment
  recovers the translated Z. Thus relations of Z to other rectangles,
  in particular disjointness modulo Z, are transported.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Room

open scoped Ac

variable {I : Type} {n : I → ℝ} {R : AR n} {S : R.Stationary}
  {v : I} {X : R.C} (Q : R.Room S v X)
  {U V : Sb (R.gen X)} {l d t : ℝ}

local notation "rect" => Q.prism.strip
local notation "σ" => shift (0 : Q)

/- Elementary rectangle operations specialized here using the room formulas. -/

lemma move_rect (a b : ℝ) (V : Sb (R.gen X)) :
    shift (rect 0 (b-a) V) a = rect a b V := by
  rw [prism_strip, prism_strip, ← Q.lift_move, S.move_sp, zero_add, sub_add_cancel]

lemma shade_inf_scalar (hl : l ≤ d) (ht : d ≤ t) (V : Sb (R.gen X)) :
    rect l t V ⊓ σ d = rect l d V := by
  rw [prism_strip, prism_strip, ← Q.lift_pull le_rfl ht hl, (R.sp_strict v V).pull hl ht]

lemma shade_sup_scalar (hl : l ≤ d) (ht : d ≤ t) (V : Sb (R.gen X)) :
    rect l t V ⊔ σ d = rect d t V := by
  rw [prism_strip, prism_strip, ← Q.lift_push hl le_rfl, (R.sp_strict v V).push hl ht]

/-- Looking at a shutter cut as a room point. -/
def see (A : Sb (R.shutter v U l t)) : Q :=
  Q.lift (((R.shutterIncl v U).seg l t).push A)

variable {A B : Sb (R.shutter v U l t)}

theorem see_le : Q.see A ≤ Q.see B ↔ A ≤ B := by
  rw [see, see, Q.lift_le, (R.shutterMono ..).push_le_push]

theorem rk_see (A : Sb (R.shutter v U l t)) :
    rk (Q.see A) = len _ (R.gen X) * l + rk A := by
  rw [see, Q.rk_lift, Sb.rk_eq, Length.sb_push_monic _ (R.shutterMono ..)]
  rfl

theorem see_inf (A B : Sb (R.shutter v U l t)) :
    Q.see (A ⊓ B) = Q.see A ⊓ Q.see B := by
  rw [see, (R.shutterMono ..).push_inf, Q.lift_inf]
  rfl

theorem see_sup (A B : Sb (R.shutter v U l t)) :
    Q.see (A ⊔ B) = Q.see A ⊔ Q.see B := by
  rw [see, Mor.push_sup, Q.lift_sup]
  rfl

theorem see_top (U : Sb (R.gen X)) :
    Q.see (⊤ : Sb (R.shutter v U l t)) = rect l t U := by
  rw [see, Mor.push_top, shutterRange, prism_strip]

theorem sees (A : Sb (R.shutter v U l t)) : Q.see A ≤ rect l t U :=
  (Q.see_le.mpr le_top).trans_eq (Q.see_top U)

theorem see_ch (hl : l ≤ d) (ht : d ≤ t) (U : Sb (R.gen X)) :
    Q.see ((R.shutter v U).ch l d l t).range = rect l t U ⊓ σ d := by
  rw [see, ← Mor.range_seq, (R.shutterIncl v U).seg_nat le_rfl ht, Mor.range_seq,
    shutterRange, Q.lift_push le_rfl ht, sup_eq_left.mpr (Q.shift_le_lift _),
    Q.shade_inf_scalar hl ht, prism_strip]

theorem see_beam {f : Mor X X} (h : (R.gen.map f).push V ≤ U)
    (hf : (R.win v).map f = aid _) (l t) :
    Q.see ((R.beam v V U f).seg l t).range = rect l t V := by
  rw [see, R.beam_range v h hf, prism_strip]

/-- Translate by d then intersect with the rectangle. -/
def shade (U : Sb (R.gen X)) (l t : ℝ) (z : Q) (d : ℝ) :
    Sb (R.shutter v U l t) :=
  ((R.shutterIncl v U).seg l t).pull (Q.cut l t (shift z d))

theorem shade_mono (U : Sb (R.gen X)) (l t : ℝ) (z : Q) : Monotone (Q.shade U l t z) :=
  fun _ _ h => Mor.pull_mono _ (Q.cut_mono l t (shift_mono le_rfl h))

/-- Range assumptions: `z` is an origin rectangle point at height `a`;
translated, it fits into [l,t]. -/
structure Day (U : Sb (R.gen X)) (l t : ℝ) (z : Q) (d a : ℝ) : Prop where
  nonneg : 0 ≤ a
  start : l ≤ d
  finish : d + a ≤ t
  bot : 0 ≤ z
  top : z ≤ rect 0 a U

namespace Day

variable {Q} {z : Q} {a : ℝ} (h : Q.Day U l t z d a)
include h

theorem fits : a ≤ t-d :=
  le_sub_iff_add_le.mpr ((add_comm ..).trans_le h.finish)

theorem end_le : d ≤ t :=
  (le_add_of_nonneg_right h.nonneg).trans h.finish

theorem earlier {d' : ℝ} (hl : l ≤ d') (hd : d' ≤ d) : Q.Day U l t z d' a where
  nonneg := h.nonneg
  start := hl
  finish := (add_le_add_left hd _).trans h.finish
  bot := h.bot
  top := h.top

theorem cap : z ≤ σ a :=
  h.top.trans (by rw [prism_strip]; exact Q.lift_le_shift h.nonneg _)

theorem low : σ d ≤ shift z d :=
  shift_mono h.bot le_rfl

theorem high : shift z d ≤ rect d t U := by
  rw [← Q.move_rect]
  exact shift_mono (h.top.trans
    ((Q.shade_inf_scalar h.nonneg h.fits U).ge.trans inf_le_left)) le_rfl

theorem see : Q.see (Q.shade U l t z d) = shift z d ⊓ rect l t U := by
  have h1 : σ l ≤ shift z d := (shift_mono le_rfl h.start).trans h.low
  have h2 : shift z d ≤ σ t :=
    h.high.trans (by rw [prism_strip]; exact Q.lift_le_shift h.end_le _)
  rw [Room.see, shade, Mor.push_pull, shutterRange, Q.lift_inf,
    Q.lift_cut_of_mem h1 h2, prism_strip]

theorem restore : Q.see (Q.shade U l t z d) ⊔ σ d = shift z d := by
  rw [h.see, inf_sup_assoc_of_le _ h.low, Q.shade_sup_scalar h.start h.end_le,
    inf_eq_left.mpr h.high]

theorem lower (hA : Q.see A = rect l t V)
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t-d)
    (he : rect 0 (t-d) V ⊓ σ s ≤ z) :
    A ⊓ ((R.shutter v U).ch l (d+s) l t).range ≤ Q.shade U l t z d := by
  have h1 := h.start.trans (le_add_of_nonneg_right hs)
  have h2 := (add_comm ..).trans_le (le_sub_iff_add_le.mp hst)
  have he' := shift_mono he (le_refl d)
  rw [shift_inf, shift_shift, Q.move_rect, add_comm s] at he'
  rw [← Q.see_le, Q.see_inf, hA, Q.see_ch h1 h2, h.see]
  have hr := le_sup_left.trans_eq (Q.shade_sup_scalar h.start h.end_le V)
  exact le_inf ((inf_le_inf hr inf_le_right).trans he') (inf_le_right.trans inf_le_left)

theorem upper (hA : Q.see A = rect l t V)
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t-d)
    (he : z ≤ rect 0 (t-d) V ⊔ σ s) :
    Q.shade U l t z d ≤ A ⊔ ((R.shutter v U).ch l (d+s) l t).range := by
  have h0 := le_add_of_nonneg_right (a := d) hs
  have h1 := h.start.trans h0
  have h2 := (add_comm ..).trans_le (le_sub_iff_add_le.mp hst)
  have he' := shift_mono he (le_refl d)
  rw [shift_sup, shift_shift, Q.move_rect, add_comm s, ← Q.shade_sup_scalar h.start h.end_le,
    sup_assoc, sup_eq_right.mpr (shift_mono le_rfl h0)] at he'
  rw [← Q.see_le, Q.see_sup, Q.see_ch h1 h2, h.see, inf_comm (rect l t U),
    ← sup_inf_assoc_of_le _ (Q.sees A), hA]
  exact inf_le_inf he' le_rfl

theorem split {W : Sb (R.gen X)}
    (hA : Q.see A = rect l t V) (hB : Q.see B = rect l t W)
    (he : (z ⊔ rect 0 (t-d) V) ⊓ (z ⊔ rect 0 (t-d) W) = z) :
    (Q.shade U l t z d ⊔ A) ⊓ (Q.shade U l t z d ⊔ B) = Q.shade U l t z d := by
  refine le_antisymm ?_ (le_inf le_sup_left le_sup_left)
  rw [← Q.see_le, h.see]
  refine le_inf ?_ (Q.sees _)
  rw [Q.see_inf, Q.see_sup, Q.see_sup, hA, hB, h.see]
  have he' := shift_mono he.le (le_refl d)
  rw [shift_inf, shift_sup, shift_sup, Q.move_rect, Q.move_rect] at he'
  have hr (D) := le_sup_left.trans_eq (Q.shade_sup_scalar h.start h.end_le D)
  exact (inf_le_inf (sup_le_sup inf_le_left (hr V)) (sup_le_sup inf_le_left (hr W))).trans he'

theorem size (hA : Q.see A = rect l t V) :
    rk (Q.shade U l t z d ⊓ A) =
      rk (z ⊓ rect 0 a V) + (d-l) * rk V := by
  let e := Q.see (Q.shade U l t z d ⊓ A)
  have h0 : e = shift z d ⊓ rect l t V := by
    rw [show e = _ from Q.see_inf .., h.see, inf_assoc,
      inf_eq_right.mpr (Q.sees A), hA]
  have h1 : e ⊓ σ d = rect l d V := by
    rw [h0, inf_right_comm, inf_eq_right.mpr h.low, inf_comm,
      Q.shade_inf_scalar h.start h.end_le]
  have h2 : e ⊔ σ d = shift (z ⊓ rect 0 a V) d := by
    rw [h0, inf_sup_assoc_of_le _ h.low, Q.shade_sup_scalar h.start h.end_le,
      ← Q.move_rect, ← shift_inf, ← Q.shade_inf_scalar h.nonneg h.fits,
      inf_comm _ (σ a), ← inf_assoc, inf_eq_left.mpr h.cap]
  have hr := rk_sup_add_rk_inf e (σ d)
  rw [h2, h1, rk_shift, rk_shift, Q.mass, Q.rk_zero, Q.prism_strip l d,
    Q.rk_lift, R.rk_sp, max_eq_left (sub_nonneg.mpr h.start),
    show rk e = _ from Q.rk_see _] at hr
  linarith

theorem increment (hA : Q.see A = rect l t V)
    {d' : ℝ} (hl : l ≤ d') (hd : d' ≤ d) :
    rk (Q.shade U l t z d ⊓ A) - rk (Q.shade U l t z d' ⊓ A) = (d-d') * rk V := by
  rw [h.size hA, (h.earlier hl hd).size hA]
  ring

/-- Undo the intersection with the shutter, modulo the initial segment. -/
theorem flash {Y : R.C} (f : Mor X Y) :
    let cut := ((R.win v Y).ch l d l t).range
    cut ⊔ ((R.flash v U f).seg l t).push (Q.shade U l t z d) =
      cut ⊔ (((R.win v).map f).seg l t).push (Q.cut l t (shift z d)) := by
  let c := ((R.win v X).ch l d l t).range
  have hc : Q.lift c = σ d := by
    unfold c
    rw [← Mor.push_top, Q.lift_push le_rfl h.end_le, Q.lift_top h.start,
      sup_eq_left.mpr (shift_mono le_rfl h.start)]
  have he := congrArg (Q.cut l t) h.restore
  rw [← hc, Room.see, ← Q.lift_sup, Q.cut_lift] at he
  dsimp only
  rw [← he, Mor.push_sup, ← sup_assoc, AR.flash, Mor.seg_seq, Mor.seq_push]
  symm
  refine sup_eq_left.mpr (le_trans ?_ le_sup_left)
  unfold c
  rw [← Mor.range_seq, Mor.seg_nat _ le_rfl h.end_le]
  exact Mor.range_seq_le ..

end Day

/-! Transporting simple comparisons and overlaps from the origin. -/

theorem shade_compare (h : rect 0 (t-l) U ≤ rect 0 (t-l) V) :
    R.sp v U l t ≤ R.sp v V l t := by
  rw [← Q.lift_le, ← Q.prism_strip, ← Q.prism_strip, ← Q.move_rect l t U,
    ← Q.move_rect l t V]
  exact shift_mono h le_rfl

theorem shade_overlap {W : Sb (R.gen X)}
    (hA : Q.see A = rect l t V) (hB : Q.see B = rect l t W) :
    rk (A ⊓ B) = rk (rect 0 (t-l) V ⊓ rect 0 (t-l) W) := by
  have h := Q.rk_see (A ⊓ B)
  rw [Q.see_inf, hA, hB, ← Q.move_rect l t V, ← Q.move_rect l t W, ← shift_inf,
    rk_shift, Q.mass] at h
  exact add_left_cancel ((add_comm ..).trans h).symm

theorem shade_compare_join {W : Sb (R.gen X)}
    (h : rect 0 (d-l) U ≤ rect 0 (t-l) V ⊔ rect 0 (t-l) W)
    (ht : d ≤ t) :
    ((R.win v X).ch l d l t).push (R.sp v U l d) ≤
      R.sp v V l t ⊔ R.sp v W l t := by
  have h' := shift_mono h (le_refl l)
  rw [Q.move_rect, shift_sup, Q.move_rect, Q.move_rect, prism_strip, prism_strip,
    prism_strip, ← Q.lift_sup] at h'
  rw [← Q.lift_le, Q.lift_push le_rfl ht, sup_eq_left.mpr (Q.shift_le_lift _)]
  exact h'

theorem shade_reverse {W : Sb (R.gen X)}
    (h : rect 0 (d-l) U ≤ rect 0 (t-l) V ⊔ rect 0 (t-l) W)
    (ht : d ≤ t) {Y : R.C} (f : Mor X Y) :
    ((R.flash v U f).seg l d ≫ₐ (R.win v Y).ch l d l t).range ≤
      ((R.flash v V f).seg l t).range ⊔ ((R.flash v W f).seg l t).range := by
  rw [flash_range, flash_range, ← Mor.push_sup, AR.flash, Mor.seg_seq,
    Mor.seq_assoc, ← Mor.seg_nat _ le_rfl ht, Mor.range_seq, Mor.seq_push, shutterRange]
  exact Mor.push_mono _ (Q.shade_compare_join h ht)

end OAI.NumberTheory.Langlands.AR.Room
