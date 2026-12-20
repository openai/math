module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope

/-!
# Slope laws on intervals

`Segment a b`: good degree on ambient lattice, a ≤ b regular.
`seg a b`: slope on [a,b].
`onSeg a b`: restriction to [a,b], retaining absolute degrees and lengths, useful for
optimizers. Its H encodes `seg` via option formulas (anchoring at endpoints).

Subadditivity under splitting, with equality for a split at optimizer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [ValLat L] {a b : L}

namespace Deg.Segment

scoped instance (priority := low) : ValLat (Icc a b) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := by
    rw [sub_add_sub_comm]
    change len (x.val ⊓ y.val) + len (x.val ⊔ y.val) - _ = _
    rw [len_val, ← sub_add_sub_comm]

lemma len_icc (x : Icc a b) : len x = len x.val - len a := rfl

scoped instance (priority := low) [Fact (a ≤ b)] : LenZero (Icc a b) :=
  ⟨sub_self _⟩

lemma gap_icc (x y : Icc a b) : gap x y = gap x.val y.val :=
  sub_sub_sub_cancel_right ..

scoped instance (priority := low) [PseudoMetricSpace L] [DistRank L] :
    DistRank (Icc a b) where
  eq x y := by rw [Subtype.dist_eq, DistRank.eq, d1, d1, gap_icc, gap_icc]

end Deg.Segment

namespace Deg
open scoped Segment

section
variable (D : Deg L ℝ) (a b : L)

abbrev seg : SLaw := (D.interval a b).slope

abbrev onSeg := D.restrict (· ∈ Icc a b)

lemma score_interval (t : ℝ) (x : Icc a b) :
    (D.interval a b).score t x = D.score t x - D.score t a := by
  simp only [score, deg_interval, Segment.len_icc]
  ring

end

structure Segment [OrderBot L] [TopologicalSpace L] (D : Deg L ℝ) (a b : L) : Prop where
  good : D.Good
  left : D.Reg a
  right : D.Reg b
  le : a ≤ b

variable [OrderBot L]
variable {D : Deg L ℝ} {c x u : L} {s t : ℝ}

section
variable [TopologicalSpace L]

lemma Good.segment (h : D.Good) (ha : D.Reg a) (hb : D.Reg b) (le : a ≤ b) :
    D.Segment a b := ⟨h, ha, hb, le⟩

lemma Good.left (h : D.Good) (ha : D.Reg a) : D.Segment ⊥ a := h.segment h.bot ha bot_le

lemma FullOn.right (h : D.FullOn u) (ha : D.Reg a) : D.Segment a u :=
  h.segment ha h.top (h.le ha)

lemma FullOn.whole (h : D.FullOn u) : D.Segment ⊥ u := h.left h.top

lemma FullOn.onSeg (h : D.FullOn u) : (D.onSeg ⊥ u).Same D where
  iff _ := ⟨And.left, fun hx => ⟨hx, bot_le, h.le hx⟩⟩
  eq _ := rfl

namespace Segment
variable (h : D.Segment a b)
include h

lemma trans (k : D.Segment b c) : D.Segment a c :=
  h.good.segment h.left k.right (h.le.trans k.le)

lemma pre (hx : (D.onSeg a b).Reg x) : D.Segment a x :=
  h.good.segment h.left hx.1 hx.2.1

lemma post (hx : (D.onSeg a b).Reg x) : D.Segment x b :=
  h.good.segment hx.1 h.right hx.2.2

lemma fact : Fact (a ≤ b) := ⟨h.le⟩

lemma full [Fact (a ≤ b)] : (D.interval a b).Full :=
  h.good.full_interval h.left h.right

lemma left' : (D.onSeg a b).Reg a := ⟨h.left, le_rfl, h.le⟩
lemma right' : (D.onSeg a b).Reg b := ⟨h.right, h.le, le_rfl⟩

lemma sortable : (D.onSeg a b).Sortable :=
  h.good.sortable.restrict_Icc ⟨_, h.left'⟩

lemma feasible : (D.onSeg a b).Feasible := h.sortable.toFeasible

lemma closedLaw [OrderClosedTopology L] : (D.onSeg a b).ClosedLaw :=
  h.good.closedLaw.restrict_Icc ⟨_, h.left'⟩

variable [LenZero L]

lemma score_le (hx : (D.onSeg a b).Reg x) (t) :
    D.score t x ≤ (D.onSeg a b).H t := h.feasible.score_le_H t hx

lemma H_le_iff {z} : (D.onSeg a b).H t ≤ z ↔
    ∀ x, (D.onSeg a b).Reg x → D.score t x ≤ z := h.feasible.H_le_iff

lemma H_interval (t) :
    (D.interval a b).H t = (D.onSeg a b).H t - D.score t a := by
  have := h.fact
  apply le_antisymm
  · rw [h.full.H_le_iff]
    intro x hx
    rw [score_interval]
    exact sub_le_sub (h.score_le ⟨hx, x.prop⟩ t) le_rfl
  · rw [sub_le_iff_le_add, h.H_le_iff]
    intro x hx
    rw [← sub_le_iff_le_add, ← score_interval D a b t ⟨x,hx.2⟩]
    exact h.full.score_le_H t hx.1

lemma opt_interval (x : Icc a b) :
    (D.interval a b).Opt t x ↔ (D.onSeg a b).Opt t x := by
  rw [Opt, Opt, reg_interval, h.H_interval, score_interval, sub_left_inj]
  simp only [onSeg, reg_restrict, x.prop, and_true]
  rfl

lemma opt_of_subset {a' b' : L} (k : D.Segment a' b') (l : a' ≤ a) (r : b ≤ b')
    (o : (D.onSeg a' b').Opt t x) (hx : x ∈ Icc a b) : (D.onSeg a b).Opt t x := by
  rw [h.feasible.opt_iff]
  rw [k.feasible.opt_iff] at o
  exact ⟨⟨o.1.1, hx⟩, fun y hy => o.2 y ⟨hy.1, l.trans hy.2.1, hy.2.2.trans r⟩⟩

lemma opt (o : D.Opt t x) (hx : x ∈ Icc a b) : (D.onSeg a b).Opt t x := by
  rw [h.feasible.opt_iff]
  rw [h.good.opt_iff] at o
  exact ⟨⟨o.1, hx⟩, fun y hy => o.2 y hy.1⟩

variable (k : D.Segment b c)
include k

lemma H_le (t) :
    (D.onSeg a c).H t ≤ (D.onSeg a b).H t + (D.onSeg b c).H t - D.score t b := by
  rw [(h.trans k).H_le_iff]
  rintro x ⟨hx, l, r⟩
  rw [le_sub_iff_add_le]
  have w := h.good.score_supermod hx h.right t
  rw [add_comm _ (D.score t (x ⊓ b))] at w
  exact w.trans
    (add_le_add
      (h.score_le ⟨h.good.inf hx h.right, le_inf l h.le, inf_le_right⟩ _)
      (k.score_le ⟨h.good.sup hx h.right, le_sup_right, sup_le r k.le⟩ _))

lemma H_mono_left (t) : (D.onSeg a b).H t ≤ (D.onSeg a c).H t := by
  rw [h.H_le_iff]
  rintro x ⟨hx, l, r⟩
  exact (h.trans k).score_le ⟨hx, l, r.trans k.le⟩ _

lemma H_mono_right (t) : (D.onSeg b c).H t ≤ (D.onSeg a c).H t := by
  rw [k.H_le_iff]
  rintro x ⟨hx, l, r⟩
  exact (h.trans k).score_le ⟨hx, h.le.trans l, r⟩ _

lemma opt_split : (D.onSeg a c).Opt t b ↔
    (D.onSeg a b).Opt t b ∧ (D.onSeg b c).Opt t b := by
  refine ⟨fun o => ⟨h.opt_of_subset (h.trans k) le_rfl k.le o h.right'.2,
    k.opt_of_subset (h.trans k) h.le le_rfl o k.left'.2⟩, ?_⟩
  rintro ⟨⟨-,hl⟩,⟨-,hr⟩⟩
  change D.score _ _ = _ at hl hr
  have x : (D.onSeg a c).Reg b := ⟨h.right, h.le, k.le⟩
  refine ⟨x, ((h.trans k).score_le x t).antisymm ((h.H_le k t).trans ?_)⟩
  rw [← hl, ← hr, add_sub_cancel_right]

end Segment

lemma FullOn.seg [LenZero L] (h : D.FullOn u) : D.seg ⊥ u = D.slope :=
  slope_congr fun t => by
    rw [h.whole.H_interval, h.onSeg.H]
    simp [score, h.deg_bot, LenZero.len_bot]

end

variable [LenZero L] [PseudoMetricSpace L] [DistRank L]

namespace Segment
variable (h : D.Segment a b)
include h

omit [LenZero L] in
lemma mass : (D.seg a b).mass = len b - len a :=
  have := h.fact
  h.full.mass

omit [LenZero L] in
lemma moment : (D.seg a b).moment = D.deg b - D.deg a :=
  have := h.fact
  h.full.moment

lemma call (t) : (D.seg a b).call t = (D.onSeg a b).H t - D.score t a := by
  have := h.fact
  rw [seg, h.full.call, h.H_interval]

lemma put (t) : (D.seg a b).put t = (D.onSeg a b).H t - D.score t b := by
  have := h.fact
  rw [seg, h.full.put, h.H_interval, score_interval, sub_sub_sub_cancel_right]
  rfl

lemma upper : (D.seg a b).Upper t ↔ (D.onSeg a b).Opt t a := by
  rw [SLaw.upper_iff, h.call, sub_eq_zero, eq_comm, Opt, and_iff_right h.left']
  rfl

lemma lower : (D.seg a b).Lower t ↔ (D.onSeg a b).Opt t b := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, eq_comm, Opt, and_iff_right h.right']
  rfl

lemma upper_iff : (D.seg a b).Upper t ↔
    ∀ x, D.Reg x → x ∈ Icc a b → D.score t x ≤ D.score t a := by
  rw [h.upper, h.feasible.opt_iff, and_iff_right h.left']
  simp only [onSeg, reg_restrict, and_imp]
  rfl

lemma lower_iff : (D.seg a b).Lower t ↔
    ∀ x, D.Reg x → x ∈ Icc a b → D.score t x ≤ D.score t b := by
  rw [h.lower, h.feasible.opt_iff, and_iff_right h.right']
  simp only [onSeg, reg_restrict, and_imp]
  rfl

lemma lower_of_opt (o : D.Opt t b) : (D.seg a b).Lower t :=
  h.lower.mpr (h.opt o h.right'.2)

lemma upper_of_opt (o : D.Opt t a) : (D.seg a b).Upper t :=
  h.upper.mpr (h.opt o h.left'.2)

variable (k : D.Segment b c)
include k

lemma call_subadd (t) :
    (D.seg a c).call t ≤ (D.seg a b).call t + (D.seg b c).call t := by
  rw [(h.trans k).call, h.call, k.call]
  linarith [h.H_le k t]

lemma put_subadd (t) :
    (D.seg a c).put t ≤ (D.seg a b).put t + (D.seg b c).put t := by
  rw [(h.trans k).put, h.put, k.put]
  linarith [h.H_le k t]

lemma call_mono (t) : (D.seg a b).call t ≤ (D.seg a c).call t := by
  rw [h.call, (h.trans k).call]
  exact sub_le_sub (h.H_mono_left k t) le_rfl

lemma put_mono (t) : (D.seg b c).put t ≤ (D.seg a c).put t := by
  rw [k.put, (h.trans k).put]
  exact sub_le_sub (h.H_mono_right k t) le_rfl

lemma opt_iff : (D.onSeg a c).Opt t b ↔
    (D.seg a b).Lower t ∧ (D.seg b c).Upper t := by
  rw [h.opt_split k, h.lower, k.upper]

lemma H_add (o : (D.onSeg a c).Opt s b) (t) :
    (D.onSeg a c).H t = (D.onSeg a b).H t + (D.onSeg b c).H t - D.score t b := by
  apply (h.H_le k t).antisymm
  obtain ⟨l,r⟩ := (h.opt_iff k).mp o
  rcases le_total s t with st|ts
  · have z := (r.mono st).call
    rw [k.call] at z
    linarith [h.H_mono_left k t]
  · have z := (l.mono ts).put
    rw [h.put] at z
    linarith [h.H_mono_right k t]

lemma add (o : (D.onSeg a c).Opt t b) :
    D.seg a c = D.seg a b + D.seg b c := by
  refine SLaw.call_ext fun s => ?_
  rw [SLaw.call_add, (h.trans k).call, h.H_add k o, h.call, k.call]
  ring

lemma add_of_opt (o : D.Opt t b) : D.seg a c = D.seg a b + D.seg b c :=
  h.add k ((h.trans k).opt o ⟨h.le,k.le⟩)

end Segment

omit [LenZero L] in
lemma Good.seg_self (h : D.Good) (ha : D.Reg a) : D.seg a a = 0 := by
  rw [← SLaw.mass_eq_zero, (h.segment ha ha le_rfl).mass, sub_self]

lemma FullOn.split_iff (h : D.FullOn u) (hx : D.Reg x) :
    D.Opt t x ↔ (D.seg ⊥ x).Lower t ∧ (D.seg x u).Upper t := by
  rw [← (h.left hx).opt_iff (h.right hx), h.onSeg.opt]

lemma FullOn.split (h : D.FullOn u) (hx : D.Opt t x) :
    D.slope = D.seg ⊥ x + D.seg x u :=
  h.seg.symm.trans ((h.left hx.1).add_of_opt (h.right hx.1) hx)

end Deg
end OAI.NumberTheory.BSD.RADCOM
