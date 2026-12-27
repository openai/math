module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.State
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Step
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.SM

/-!
# Metric rigidity and diamonds

The purely lattice-theoretic parts of the path argument. `tilt_transfer` gives
the metric rigidity step. `Crown.badge` uses the invariants of an adjacent pair
to show that its clipped square is sharp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.Filter Filter Topology

namespace Macro

variable {I : Type} {e : Macro I}

namespace Obj

/-!
# Metric helpers

The main purpose is d²-based information passing through lenses.
-/

variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]
variable {x y z w : e.Obj X} {a b s t : ℝ}

/-- Finite normalized distance. -/
def Touch (x y : e.Obj X) : Prop := (x.d2 y).Small

/-- Zero normalized distance. -/
def Kiss (x y : e.Obj X) : Prop := x.d2 y = 0

lemma Touch.small (h : x.Touch y) : (x.d2 y).Small := h
lemma Kiss.zero (h : x.Kiss y) : x.d2 y = 0 := h

lemma Kiss.refl (x : e.Obj X) : x.Kiss x := d2_self x

lemma Kiss.symm (h : x.Kiss y) : y.Kiss x :=
  (d2_comm ..).trans h

lemma Kiss.trans (h : x.Kiss y) (k : y.Kiss z) : x.Kiss z :=
  d2_zero_trans h k

lemma Kiss.touch (h : x.Kiss y) : x.Touch y := by
  rw [Touch, h.zero]
  exact Dim.small_zero

lemma Touch.refl (x : e.Obj X) : x.Touch x := (Kiss.refl x).touch

lemma Touch.symm (h : x.Touch y) : y.Touch x := by
  rw [Touch, d2_comm]
  exact h

lemma Touch.trans (h : x.Touch y) (k : y.Touch z) : x.Touch z :=
  ((h.small.add k.small).smul 2).of_nonneg_le (d2_nonneg ..) (d2_triangle' ..)

lemma Touch.meet (h : x.Touch y) : (x ⊓ y).Touch y :=
  h.small.of_nonneg_le (d2_nonneg ..) (by
    simpa only [inf_idem] using d2_inf_le x y y)

lemma Kiss.meet (h : x.Kiss z) (k : y.Kiss w) :
    (x ⊓ y).Kiss (z ⊓ w) := by
  rw [Kiss]
  dlinarith [d2_nonneg (x ⊓ y) (z ⊓ w), d2_nonneg (x ⊔ y) (z ⊔ w),
    h.zero, k.zero, d2_compare x y z w]

lemma Kiss.join (h : x.Kiss z) (k : y.Kiss w) :
    (x ⊔ y).Kiss (z ⊔ w) := by
  rw [Kiss]
  dlinarith [d2_nonneg (x ⊓ y) (z ⊓ w), d2_nonneg (x ⊔ y) (z ⊔ w),
    h.zero, k.zero, d2_compare x y z w]

variable {F : e.Obj X → e.Obj Y}

lemma Focus.kiss (hf : Focus F) (h : x.Kiss y) : (F x).Kiss (F y) :=
  le_antisymm ((hf.d2_le x y).trans_eq h.zero) (d2_nonneg ..)

lemma Focus.touch (hf : Focus F) (h : x.Touch y) : (F x).Touch (F y) :=
  h.small.of_nonneg_le (d2_nonneg ..) (hf.d2_le x y)

private lemma Kiss.dist_le (h : x.Kiss y) (k : y.Touch z) : x.d2 z ≤ y.d2 z := by
  apply Dim.le_of_eps_smul k.small
  intro b hb
  have one : 0 < 1 / (1+b) := by positivity
  have two : 0 < b / (1+b) := by positivity
  apply (smul_le_smul_iff_of_pos_left (mul_pos one two)).mp
  refine (d2_triangle _ _ y one.le two.le (by field_simp)).trans_eq ?_
  rw [h.zero, smul_zero, zero_add,
    show y.d2 z + b • y.d2 z = (1+b) • y.d2 z by module, smul_smul]
  congr 1
  field_simp

lemma Kiss.d2_left (h : x.Kiss y) (k : y.Touch z) : x.d2 z = y.d2 z :=
  (h.dist_le k).antisymm (h.symm.dist_le (h.touch.trans k))

lemma Kiss.d2_right (h : x.Kiss y) (k : z.Touch y) : z.d2 x = z.d2 y := by
  rw [d2_comm z x, h.d2_left k.symm, d2_comm y z]

/-- Square decomposition at an interior shift. -/
lemma d2_seam (x y : e.Obj X) (t : ℝ) :
    x.d2 (x ⊓ y.shift t) + (x ⊓ y.shift t).d2 y + (2*t) • x.D (y.shift t) =
      x.d2 y := by
  have k := d2_via_inf x (y.shift t)
  rw [d2_shift_right, d2_comm _ x, d2_shift_right (x ⊓ _) y] at k
  rw [D_len_inf]
  dlinarith [k]

/-- Rigidity. If an observer captures d², it captures positive-shift D
whenever meet with the shifted object is preserved. -/
lemma Focus.D_of_square (hf : Focus F)
    (h : (F x).d2 (F y) = x.d2 y)
    (ht : 0 < t) (hm : F (x ⊓ y.shift t) = F x ⊓ (F y).shift t) :
    (F x).D ((F y).shift t) = x.D (y.shift t) := by
  apply le_antisymm
  · rw [← hf.shift]
    exact hf.D_le ..
  · apply (smul_le_smul_iff_of_pos_left (mul_pos (by norm_num : (0:ℝ)<2) ht)).mp
    have l := d2_seam (F x) (F y) t
    rw [← hm, h] at l
    dlinarith [l, d2_seam x y t, hf.d2_le x (x ⊓ y.shift t), hf.d2_le (x ⊓ y.shift t) y]

lemma Focus.D_cold (hf : Focus F) (hx : x.Caps 0 1) (hp : (F x).Pure 0 1)
    (h : (F x).d2 (e.anchor Y 0) = x.d2 (e.anchor X 0))
    (ht : 0 < t) (ht' : t ≤ 1) :
    (F x).D (e.anchor Y t) = x.D (e.anchor X t) := by
  rw [← hf.anchor] at h
  have hm : F (x ⊓ (e.anchor X 0).shift t) = F x ⊓ (F (e.anchor X 0)).shift t := by
    rw [hf.anchor, anchor_shift, anchor_shift, zero_add,
      ← clip_lo hx.lo, ← clip_lo hp.caps.lo]
    exact hf.clip hx hp le_rfl ht.le ht'
  simpa only [hf.anchor, anchor_shift, zero_add] using hf.D_of_square h ht hm

lemma Focus.clip_size_hot (hf : Focus F) (hx : x.Caps 0 1) (hot : F x = e.anchor Y 1)
    (h : (F x).d2 (e.anchor Y 0) = x.d2 (e.anchor X 0))
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    (x.clip s t).len - s • e.span X = (t-s) • e.span Y := by
  have hp : (F x).Pure 0 1 := hot ▸ pure_anchor_hi zero_le_one
  rw [len_clip_D _ hst, ← hf.D_cold hx hp h hs (hst.trans ht),
    ← hf.D_cold hx hp h (hs.trans_le hst) ht, ← len_clip_D _ hst,
    hp.clip_len hs.le hst ht, hot, size_anchor_hi zero_lt_one]

private lemma cost (hf : Focus F) (h : y ≤ x.shift (t-s)) :
    (F y).len ≤ (F x).len + (t-s) • e.span Y := by
  rw [← len_shift, ← hf.shift]
  exact len_mono (hf.mono h)

variable {j : Wire Z X} {q : Wire X Y}

/-- Interior length upper bound from the quotient. -/
lemma clip_len_upper (x : e.Obj X) (h : e.SES j q) (hst : s ≤ t) :
    (x.clip s t).len - s • e.span X ≤
      (t-s) • e.span Z + (((x.out q).clip s t).len - s • e.span Y) := by
  have a : (x ⊓ e.anchor X t) ≤ (x ⊓ e.anchor X s).shift (t-s) := by
    rw [inf_shift, anchor_shift, add_sub_cancel]
    exact inf_le_inf (x.le_shift (sub_nonneg.mpr hst)) le_rfl
  have c := cost (ins_focus h.inj) a
  rw [len_clip _ hst, len_clip _ hst, ← len_ses _ h,
    ← len_ses (x ⊓ e.anchor X s) h, out_inf _ _ h.surj, out_inf _ _ h.surj,
    anchor_out h.surj, anchor_out h.surj]
  dlinarith [c]

lemma clip_len_lower (h : e.SES j q) (hst : s ≤ t) (ht : t < 1)
    (warm : (x.ins j).d2 (e.anchor Z 1) = 0) :
    (t-s) • e.span Z ≤ (x.clip s t).len - s • e.span X := by
  have b : e.anchor Z t ≤ x.ins j := by
    rw [← shift_le_shift (t := 1-t), anchor_shift, add_sub_cancel]
    exact le_shift_of_d2_zero ((d2_comm ..).trans warm) (sub_pos.mpr ht)
  have l : (x ⊔ e.anchor X t).len ≤ (x ⊔ e.anchor X s).len + (t-s) • e.span Y := by
    rw [← len_ses _ h, ← len_ses (x ⊔ e.anchor X s) h, ins_sup _ _ h.inj,
      ins_sup _ _ h.inj, anchor_ins h.inj, anchor_ins h.inj, sup_eq_left.mpr b,
      sup_eq_left.mpr ((anchor_mono hst).trans b), add_assoc]
    apply add_le_add le_rfl
    apply cost (out_focus h.surj)
    rw [sup_shift, anchor_shift, add_sub_cancel]
    exact sup_le_sup (x.le_shift (sub_nonneg.mpr hst)) le_rfl
  rw [len_clip_D _ hst, D_len_sup, D_len_sup, len_anchor, len_anchor, ← span_ses h]
  dlinarith [l]

lemma Pure.diamond_arm (hx : x.Caps a b) (hy : y.Caps a b)
    (hm : (x ⊓ y).Pure a b) (hj : (x ⊔ y).Pure a b) : x.Pure a b := by
  have d := (hm.sat hj (inf_le_left.trans le_sup_left)).square
  rw [d2_diamond, d2_via_inf, show (x ⊔ y).len = x.len + y.len - (x ⊓ y).len from
    (eq_sub_iff_add_eq.mpr (valuation ..))] at d
  apply hm.of_sat hx
  refine ⟨sub_nonneg.mpr hx.le, inf_le_left, hm.caps.gap hx, ?_⟩
  dlinarith [d, d2_bound_ord inf_le_left (hm.caps.gap hx),
    d2_bound_ord inf_le_right (hm.caps.gap hy)]

lemma Pure.clip_unit_diff (hx : x.Pure 0 1) (hy : y.Pure 0 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (x.clip s t).len - (y.clip s t).len = (t-s) • (x.len - y.len) := by
  have a := hx.clip_len hs hst ht
  have b := hy.clip_len hs hst ht
  simp [size] at a b
  dlinarith [a,b]

lemma anchor_d2 (a b : ℝ) :
    (e.anchor X a).d2 (e.anchor X b) = (b - a)^2 • e.span X := by
  simpa [anchor_shift] using (e.anchor X a).d2_shift_self (b - a)

/-- No new amplification deficit in a clip with pure upper end. -/
lemma Pure.clip_amplitude (hj : x.Pure a b)
    (hy : y.Caps a b) (hz : z.Caps a b) (hyx : y ≤ x) (hzx : z ≤ x)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ((x.clip s t).len - (y.clip s t).len) - (z.clip s t).D (y.clip s t) ≤
      (x.len - y.len) - z.D y := by
  have h := D_sup_le (x.shift (t-b)) ((z ⊔ y).shift (t-b)) (e.anchor X s)
  rw [D_shift, ← hj.clip_lower hs hst ht, sup_shift, sup_sup_distrib_right] at h
  have k := (D_mono le_rfl (sup_le_sup (hz.clip_lower hst ht)
    (hy.clip_lower hst ht))).trans h
  rw [D_of_ge (sup_le hzx hyx), D_of_ge (sup_le (clip_mono hzx s t) (clip_mono hyx _ _))] at k
  rw [D_len_sup, D_len_sup]
  dlinarith [k]

/-- Read side lengths and distances from a finite resolution witness.
Lengths here normalized to 1/2 sides. -/
lemma Lens.read_half (hf : Lens F) (span : e.span Y = 2)
    (hx : x.Caps (1/4) (3/4)) (hy : y.Caps (1/4) (3/4))
    (len : (x ⊔ y).len - (x ⊓ y).len ≤ 1)
    (meet : F (x ⊓ y) = e.anchor Y (1/4))
    (join : F (x ⊔ y) = e.anchor Y (3/4))
    (left : (F x).d2 (e.anchor Y (1/4)) = Dim.ofReal _ (1/4))
    (right : (F y).d2 (e.anchor Y (1/4)) = Dim.ofReal _ (1/4)) :
    Sharp F (x ⊓ y) (x ⊔ y) ∧
      x.len - (x ⊓ y).len = Dim.ofReal _ (1/2) ∧
      y.len - (x ⊓ y).len = Dim.ofReal _ (1/2) ∧
      (x ⊓ y).d2 x = Dim.ofReal _ (1/4) ∧
      (x ⊓ y).d2 y = Dim.ofReal _ (1/4) := by
  have sharp : Sharp F (x ⊓ y) (x ⊔ y) := by
    have le : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
    refine ⟨le, (hf.len_le le).antisymm (len.trans ?_)⟩
    rw [meet, join, len_anchor, len_anchor, span]
    dlinarith
  rw [d2_comm, ← meet, hf.square (hf.sub sharp le_rfl inf_le_left le_sup_left)] at left
  rw [d2_comm, ← meet, hf.square (hf.sub sharp le_rfl inf_le_right le_sup_right)] at right
  refine ⟨sharp, ?_, ?_, left, right⟩ <;>
    dlinarith [len, valuation x y, left, right,
      d2_bound_ord inf_le_left ((hx.inf hy).gap hx),
      d2_bound_ord inf_le_right ((hx.inf hy).gap hy)]

end Obj

open Obj

/-!
# Lenses for path geometry

Full-band objects with two wires. We use

* quotient-negative lens (rake),
* subgroup-nonnegative lens (trunk),
* active band finite witness (prism).

Anchors through these lenses serve as origins for the distance geometry
(the full-depth anchors may be very far away from our playing field).
-/

variable (e)

abbrev Glass := e.full.Obj (film I (Fin 2)).L

/-- Negative digits. -/
def rakeBand (I : Type) : Strip (I × ℕ) (Fin 2) :=
  fun j _ => ⟨-j.2,0,by omega⟩

/-- Nonnegative digits. -/
def trunkBand (I : Type) : Strip (I × ℕ) (Fin 2) :=
  fun j _ => ⟨0,j.2,by omega⟩

def rake (x : e.Glass) := x.digits (rakeBand I)
def trunk (x : e.Glass) := x.digits (trunkBand I)
def prism (x : e.Glass) := x.digits e.active.outer

lemma rake_split : e.full.Split (film I (Fin 2)) (rakeBand I) (trunkBand I) :=
  Eventually.of_forall fun _ _ => ⟨rfl,rfl,rfl⟩

lemma fits_rake : e.full.Fits e.active.outer (rakeBand I) :=
  (e.fits_film e.active).mono fun _ h j => ⟨(h j).1,le_rfl⟩

lemma rake_lens : Lens e.rake := digits_lens e.rake_split.low.fits
lemma trunk_lens : Lens e.trunk := digits_lens e.rake_split.high.fits
lemma prism_lens : Lens e.prism := digits_lens (e.fits_film _)

lemma rake_digits (x : e.Glass) : (e.rake x).digits e.active.outer = e.prism x :=
  x.digits_comp e.rake_split.low.fits e.fits_rake

/-- Rake d² to cold. -/
def pullCost (x : e.Glass) := (e.rake x).d2 (e.full.anchor _ 0)

/-- Trunk d² to hot. -/
def pushCost (x : e.Glass) := (e.trunk x).d2 (e.full.anchor _ 1)

def tiltCost (x : e.Glass) := e.pullCost x - e.pushCost x

structure InSight (x : e.Glass) : Prop where
  pull : (e.pullCost x).Small
  push : (e.pushCost x).Small

variable {e} {x y : e.Glass}

lemma InSight.touch (h : e.InSight y) (d : x.Touch y) : e.InSight x where
  pull := ((e.rake_lens.touch d).trans h.pull).small
  push := ((e.trunk_lens.touch d).trans h.push).small

lemma InSight.kiss (h : e.InSight y) (d : x.Kiss y) : e.tiltCost x = e.tiltCost y :=
  congrArg₂ _ ((e.rake_lens.kiss d).d2_left h.pull) ((e.trunk_lens.kiss d).d2_left h.push)

lemma InSight.tilt (h : e.InSight x) : (e.tiltCost x).Small := h.pull.sub h.push

lemma tiltCost_dom (hx : x.Caps 0 1) (hy : y.Caps 0 1) (h : x ≤ y) :
    x.d2 y ≤ (2 : ℝ) • (e.tiltCost y - e.tiltCost x) := by
  refine (d2_split_bound e.rake_split h).trans
    (smul_le_smul_of_nonneg_left ?_ (by norm_num))
  have k := d2_chain (e.rake_lens.caps hx).lo (e.rake_lens.mono h)
  rw [d2_comm _ (e.rake x), d2_comm (e.full.anchor _ _) (e.rake y)] at k
  change (e.rake x).d2 (e.rake y) + (e.trunk x).d2 (e.trunk y) ≤ _
  unfold tiltCost pullCost pushCost
  dlinarith [k, d2_chain (e.trunk_lens.mono h) (e.trunk_lens.caps hy).hi]

lemma tiltCost_pair (hx : x.Caps 0 1) (hy : y.Caps 0 1) :
    x.d2 y ≤ (2 : ℝ) •
      ((e.tiltCost x - e.tiltCost (x ⊓ y)) + (e.tiltCost y - e.tiltCost (x ⊓ y))) := by
  rw [d2_via_inf, smul_add]
  exact add_le_add (tiltCost_dom (hx.inf hy) hx inf_le_left)
    (tiltCost_dom (hx.inf hy) hy inf_le_right)

variable (e)

/-- Interior clip and the three witnesses. -/
def quarters (x : e.Glass) := x.clip (1/4) (3/4)
def prismCost (a : ℝ) (x : e.Glass) := (e.prism x).d2 (e.full.anchor _ a)

lemma quarters_caps (x : e.Glass) : (e.quarters x).Caps (1/4) (3/4) :=
  x.caps_clip (by norm_num)

/-- Invariants stated as distances to anchors (transportable along edges).
Here x',y' stand for quarters of x,y. -/
structure Crown (x y x' y' : e.Glass) : Prop where
  push : e.pushCost (x ⊓ y) = 0
  pull : e.pullCost (x ⊔ y) = 2
  hot : e.prismCost 1 (x ⊔ y) = 0
  meet : e.prismCost (1/4) (x' ⊓ y') = 0
  join : e.prismCost (3/4) (x' ⊔ y') = 0
  left : e.prismCost (1/4) x' = Dim.ofReal _ (1/4)
  right : e.prismCost (1/4) y' = Dim.ofReal _ (1/4)

theorem span_prism : e.full.span e.active.outer.L = 2 := by
  rw [span_strip]
  simp [Strip.outer, active]
  rw [show e.full.scale _ = _ from e.dense_log_two_steps]
  dlinarith

variable {e}

lemma prism_anchor {a : ℝ} (h : e.prismCost a x = 0) :
    e.prism x = e.full.anchor _ a :=
  eq_of_d2_zero (by rw [e.span_prism]; simpa using Dim.small_ofReal 2) h

lemma prismCost_anchor {a : ℝ} (h : e.prism x = e.full.anchor _ a) :
    e.prismCost a x = 0 := by
  simp [prismCost, h]

private lemma hot_len (hy : y.Caps 0 1)
    (hot : e.prismCost 1 y = 0) (pull : e.pullCost y = 2) :
    ((e.rake y).clip (1/4) (3/4)).len - (1/4:ℝ) • e.full.span (rakeBand I).L =
      1 := by
  have h : (e.rake y).digits e.active.outer = _ :=
    (e.rake_digits y).trans (prism_anchor hot)
  refine ((digits_lens e.fits_rake).clip_size_hot
    (e.rake_lens.caps hy) h ?_ (by norm_num) (by norm_num) (by norm_num)).trans ?_
  · rw [h, anchor_d2, e.span_prism, ← pullCost, pull]
    dlinarith
  · rw [e.span_prism]
    dlinarith

/-- Length sandwich across the clip, the key use of the two auxiliary lenses. -/
lemma quarter_gap (hy : y.Caps 0 1)
    (push : e.pushCost x = 0) (pull : e.pullCost y = 2) (hot : e.prismCost 1 y = 0) :
    (e.quarters y).len - (e.quarters x).len ≤ 1 := by
  have st : (1:ℝ)/4 ≤ 3/4 := by norm_num
  have k := hot_len hy hot pull
  rw [rake, digits_low _ e.rake_split.low] at k
  rw [pushCost, trunk, digits_high _ e.rake_split.high] at push
  have u := clip_len_upper y e.rake_split.ses st
  rw [k] at u
  unfold quarters
  dlinarith [u, clip_len_lower e.rake_split.ses st (by norm_num) push]

structure Badge (e : Macro I) (x y : e.Glass) : Prop where
  sharp : Sharp e.prism (x ⊓ y) (x ⊔ y)
  llen : x.len - (x ⊓ y).len = Dim.ofReal _ (1/2)
  rlen : y.len - (x ⊓ y).len = Dim.ofReal _ (1/2)
  lsq : (x ⊓ y).d2 x = Dim.ofReal _ (1/4)
  rsq : (x ⊓ y).d2 y = Dim.ofReal _ (1/4)

theorem Crown.badge (c : e.Crown x y (e.quarters x) (e.quarters y))
    (hx : x.Caps 0 1) (hy : y.Caps 0 1) :
    e.Badge (e.quarters x) (e.quarters y) := by
  have up : e.quarters x ⊔ e.quarters y ≤ e.quarters (x ⊔ y) :=
    sup_le (clip_mono le_sup_left ..) (clip_mono le_sup_right ..)
  have lo : e.quarters (x ⊓ y) ≤ e.quarters x ⊓ e.quarters y :=
    le_inf (clip_mono inf_le_left ..) (clip_mono inf_le_right ..)
  obtain ⟨s,l,r,u,v⟩ := e.prism_lens.read_half e.span_prism
    (e.quarters_caps x) (e.quarters_caps y)
    ((sub_le_sub (len_mono up) (len_mono lo)).trans
      (quarter_gap (hx.sup hy) c.push c.pull c.hot))
    (prism_anchor c.meet) (prism_anchor c.join) c.left c.right
  exact ⟨s,l,r,u,v⟩

variable {x' y' u v : e.Glass}

lemma Crown.change (c : e.Crown x y x' y') (a : u.Kiss x) (b : v.Kiss y) :
    e.Crown u v x' y' where
  push := ((e.trunk_lens.kiss (a.meet b)).trans c.push).zero
  hot := ((e.prism_lens.kiss (a.join b)).trans c.hot).zero
  pull := ((e.rake_lens.kiss (a.join b)).d2_left (by
    rw [Touch, ← pullCost, c.pull]
    simpa using Dim.small_ofReal 2)).trans c.pull
  meet := c.meet
  join := c.join
  left := c.left
  right := c.right

/-- Transfer along a pair of edges (using only invariants). -/
lemma tilt_transfer
    (hx' : x'.Caps 0 1) (hy' : y'.Caps 0 1)
    (hx : e.InSight x → e.tiltCost x = e.tiltCost x')
    (hy : e.InSight y → e.tiltCost y = e.tiltCost y')
    (hm : e.InSight (x ⊓ y) → e.tiltCost (x ⊓ y) = e.tiltCost (x' ⊓ y'))
    (view : e.InSight y) (d : x.Touch y) :
    x'.Touch y' ∧ (x.Kiss y → x'.Kiss y') := by
  have left := view.touch d
  have mid := view.touch d.meet
  have r := tiltCost_pair hx' hy'
  rw [← hm mid, ← hx left, ← hy view] at r
  constructor
  · exact (((left.tilt.sub mid.tilt).add (view.tilt.sub mid.tilt)).smul 2).of_nonneg_le
      (d2_nonneg ..) r
  · intro h
    have i : (x ⊓ y).Kiss y := by simpa using h.meet (Kiss.refl y)
    rw [view.kiss h, view.kiss i, sub_self, add_zero, smul_zero] at r
    exact r.antisymm (d2_nonneg ..)

namespace Roll

def cut (m : e.Roll .unit (Fin 2)) := m.clip Span.core_le_unit

lemma full_cut (m : e.Roll .unit (Fin 2)) :
    m.cut.full = e.quarters m.full :=
  m.full_clip _

lemma dilate_cut (m : e.Roll .unit (Fin 2)) (t : I → ℝ) :
    (m.dilate t).cut = m.cut.dilate t :=
  m.dilate_clip ..

lemma caps_unit (m : e.Roll .unit (Fin 2)) : m.full.Caps 0 1 := m.caps_full

lemma Amplify.congr {J : Span} {c : ℝ} {p q a b : e.Roll J (Fin 2)}
    (h : Amplify c p q) (ha : p.full = a.full) (hb : q.full = b.full) :
    Amplify c a b := by
  intro d z hz hd
  rw [← hb, dilate, ← (act_full_eq ..).mpr ha]
  exact h d z hz hd

lemma Amplify.cut {p q : e.Roll .unit (Fin 2)} (h : Amplify 2 p q)
    (pp : p.full.Pure 0 1) (pq : q.full.Pure 0 1)
    (hle : q.full ≤ p.full) (hlen : p.full.len - q.full.len = 2) :
    Amplify 1 p.cut q.cut := by
  intro d b hb hd
  let t i := (d i : ℝ) * Real.log 2
  have k := pp.clip_amplitude q.caps_unit (p.dilate t).caps_unit hle
    (p.dilate_le (Eventually.of_forall fun i => mul_nonneg (by positivity)
      (Real.log_nonneg (by norm_num)))) (s := 1/4) (t := 3/4)
      (by norm_num) (by norm_num) (by norm_num)
  rw [pp.clip_unit_diff pq (by norm_num) (by norm_num) (by norm_num), hlen] at k
  rw [← dilate_cut, full_cut, full_cut]
  unfold quarters
  dlinarith [k,h d b hb hd]

end Roll

/-- Lattice consequences of Step at the negative/nonnegative cuts. -/
lemma Roll.Step.marker {m : e.Roll .unit (Fin 2)} (h : m.Step) :
    m.full.Pure 0 1 ∧
      e.rake m.full = e.full.anchor _ 0 ∧
      e.trunk m.full = e.full.anchor _ 1 := by
  refine ⟨Roll.step_pure h.cool h.warm, ?_, ?_⟩
  · rw [rake, Roll.full, Roll.digits_peek _ e.rake_split.low.fits]
    exact h.cool.peek (by simp [rakeBand])
  · rw [trunk, Roll.full, Roll.digits_peek _ e.rake_split.high.fits]
    exact h.warm.peek (by simp [trunkBand])

lemma Roll.Step.cut {m : e.Roll .unit (Fin 2)} (h : m.Step) : m.cut.Step :=
  ⟨h.cool.clip _, h.warm.clip _⟩

namespace GermDiamond

variable {M A B J : e.Roll .unit (Fin 2)} (g : e.GermDiamond M A B J)

include g

lemma swap : e.GermDiamond M B A J where
  step := g.step
  meet := g.meet.trans (inf_comm ..)
  join := g.join.trans (sup_comm ..)
  left := g.right
  right := g.left
  hot := g.hot
  amp := g.amp

lemma bot : M.full ≤ A.full := g.meet.trans_le inf_le_left
lemma top : A.full ≤ J.full := le_sup_left.trans_eq g.join.symm
lemma ends : M.full ≤ J.full := g.bot.trans g.top

lemma width : J.full.len - M.full.len = 2 := by
  have k := valuation A.full B.full
  rw [← g.meet, ← g.join, g.left, g.right] at k
  dlinarith [k]

lemma zero : e.prism M.full = e.full.anchor _ 0 := by
  rw [← e.rake_digits, g.step.marker.2.1, anchor_digits e.fits_rake]

lemma one : e.prism J.full = e.full.anchor _ 1 :=
  (J.restrict_eq_digits _).symm.trans g.hot

lemma sharp : Sharp e.prism M.full J.full := by
  refine ⟨g.ends, ?_⟩
  rw [g.zero, g.one, g.width, len_anchor, len_anchor, e.span_prism]
  dlinarith

lemma sq : M.full.d2 J.full = 2 := by
  rw [← e.prism_lens.square g.sharp, g.zero, g.one, anchor_d2, e.span_prism]
  dlinarith

lemma pure_bot : M.full.Pure 0 1 := g.step.marker.1

lemma pure_top : J.full.Pure 0 1 := by
  apply g.pure_bot.of_sat J.caps_unit
  refine ⟨by norm_num, g.ends, M.caps_unit.gap J.caps_unit, ?_⟩
  rw [g.sq, g.width]
  dlinarith

lemma pure_left : A.full.Pure 0 1 :=
  Pure.diamond_arm A.caps_unit B.caps_unit (g.meet ▸ g.pure_bot) (g.join ▸ g.pure_top)

lemma touch : A.full.Touch M.full := by
  apply Touch.symm
  rw [Touch, (g.pure_bot.sat g.pure_left g.bot).square, g.left]
  simp

lemma sight : e.InSight M.full := by
  obtain ⟨-,r,t⟩ := g.step.marker
  constructor <;> simp [pullCost, pushCost, r, t, Dim.small_zero]

lemma pull : e.pullCost J.full = 2 := by
  have k := sharp_digits_of_smaller e.rake_split.low.fits e.fits_rake g.sharp
  change Sharp e.rake _ _ at k
  rw [pullCost, ← g.step.marker.2.1, d2_comm, e.rake_lens.square k, g.sq]

lemma push : e.pushCost M.full = 0 := by
  rw [pushCost, g.step.marker.2.2, d2_self]

omit g in
private lemma s : (0:ℝ) ≤ 1/4 := by norm_num
omit g in
private lemma st : (1:ℝ)/4 ≤ 3/4 := by norm_num
omit g in
private lemma t : (3:ℝ)/4 ≤ 1 := by norm_num

lemma cut_meet :
    M.cut.full = A.cut.full ⊓ B.cut.full := by
  simp only [Roll.full_cut, quarters]
  rw [g.meet, g.pure_left.clip_inf g.swap.pure_left (g.meet ▸ g.pure_bot) s st t]

lemma cut_join :
    J.cut.full = A.cut.full ⊔ B.cut.full := by
  simp only [Roll.full_cut, quarters]
  rw [g.join, g.pure_left.clip_sup g.swap.pure_left (g.join ▸ g.pure_top) s st t]

lemma cut_zero :
    e.prism M.cut.full = e.full.anchor _ (1/4) := by
  have p : (e.prism M.full).Pure 0 1 := by rw [g.zero]; exact pure_anchor_lo zero_le_one
  rw [Roll.full_cut, quarters, e.prism_lens.clip M.caps_unit p s st t, g.zero, clip,
    sup_eq_right.mpr (anchor_mono s), inf_eq_left.mpr (anchor_mono st)]

lemma cut_one :
    e.prism J.cut.full = e.full.anchor _ (3/4) := by
  have p : (e.prism J.full).Pure 0 1 := by rw [g.one]; exact pure_anchor_hi zero_le_one
  rw [Roll.full_cut, quarters, e.prism_lens.clip J.caps_unit p s st t, g.one, clip,
    sup_eq_left.mpr (anchor_mono (st.trans t)), inf_eq_right.mpr (anchor_mono t)]

lemma cut_cost :
    e.prismCost (1/4) A.cut.full = Dim.ofReal _ (1/4) := by
  have lo : M.cut.full ≤ A.cut.full := g.cut_meet.trans_le inf_le_left
  have hi : A.cut.full ≤ J.cut.full := le_sup_left.trans_eq g.cut_join.symm
  have k : Sharp e.prism M.cut.full J.cut.full := by
    refine ⟨lo.trans hi, ?_⟩
    rw [g.cut_zero, g.cut_one, len_anchor, len_anchor, e.span_prism]
    simp only [Roll.full_cut, quarters]
    rw [g.pure_top.clip_unit_diff g.pure_bot s st t, g.width]
    dlinarith
  rw [prismCost, d2_comm, ← g.cut_zero, e.prism_lens.square
      (e.prism_lens.sub k le_rfl lo hi)]
  simp only [Roll.full_cut, quarters] at lo ⊢
  rw [((g.pure_bot.pure_clip s st t).sat (g.pure_left.pure_clip s st t) lo).square,
    g.pure_left.clip_unit_diff g.pure_bot s st t, g.left]
  dlinarith

lemma crown : e.Crown A.full B.full A.cut.full B.cut.full where
  push := g.meet ▸ g.push
  pull := g.join ▸ g.pull
  hot := g.join ▸ prismCost_anchor g.one
  meet := g.cut_meet ▸ prismCost_anchor g.cut_zero
  join := g.cut_join ▸ prismCost_anchor g.cut_one
  left := g.cut_cost
  right := g.swap.cut_cost

lemma cut_eq {X : e.Roll .unit (Fin 2)} (h : X.full.Kiss A.full) :
    X.cut.full = A.cut.full := by
  rw [Roll.full_cut, Roll.full_cut]
  exact g.pure_left.clip_eq_of_d2 (by norm_num) st (by norm_num) h.symm

end GermDiamond

end Macro
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
