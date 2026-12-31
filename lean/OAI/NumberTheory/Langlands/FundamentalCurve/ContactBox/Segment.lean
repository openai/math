module

public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Proj

/-!
# Algebra for gluing edge tests: BT segments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


lemma Proj.natural {L M : Type*} [Lattice L] [Ranked L] [BoundedOrder L]
    [Lattice M] [Ranked M] [BoundedOrder M]
    (P : Proj L) (Q : Proj M) (f : L → M) (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (ha : f P.A ≤ Q.A) (hk : f P.K ≤ Q.K) (x) :
    Q.op.img (f x) = f (P.op.img x) := by
  have mono : Monotone f := fun x y hxy =>
    sup_eq_right.mp (by rw [← h,sup_eq_right.mpr hxy])
  have eq (y) : Q.K ⊔ f y = Q.K ⊔ f (P.K ⊔ y) := by
    rw [h,← sup_assoc,sup_eq_left.mpr hk]
  rw [Q.img,eq,← P.K_sup_img,← eq]
  exact Q.img_eq_of_le ((mono (P.img_le _)).trans ha)

/-- Window of width H in a BT lattice, unit mass. -/
structure Segment (H : ℝ) where
  X : Type
  [lat : Lattice X]
  [ranked : Ranked X]
  [bt : BT X]
  mass : BT.mass X = 1
  o : X
  pos : 0 < H

attribute [instance] Segment.lat Segment.ranked Segment.bt

namespace Segment

open RankIcc Set

variable {H : ℝ} (S : Segment H) {a b : ℝ}

def line := shift S.o

lemma span : S.o ≤ S.line H := le_shift _ S.pos.le

abbrev W := RankIcc S.span

lemma rk_zero : rk (⊥ : S.W) = 0 := sub_self _
lemma rk_full : rk (⊤ : S.W) = H := by
  rw [rk_eq,val_top,line,rk_shift,S.mass,one_mul,add_sub_cancel_left]

lemma gap_val (x y : S.W) : gap x.val y.val = gap x y := by
  rw [gap, gap, rk_eq,rk_eq,val_inf,sub_sub_sub_cancel_right]

def crop (a : ℝ) (x : S.W) : S.W := cut _ (shift x.val (-a))

def bar (t : ℝ) : S.W := cut _ (S.line t)

lemma crop_val (ha : 0 ≤ a) (x : S.W) :
    (S.crop a x).val = shift x.val (-a) ⊔ S.o := by
  rw [crop,val_cut,inf_eq_left.mpr ((shift_le x.val (neg_nonpos.mpr ha)).trans x.upper)]

@[simp] lemma crop_zero (x) : S.crop 0 x = x := by simp [crop]

lemma crop_le (ha : 0 ≤ a) (x) : S.crop a x ≤ x := by
  rw [le_def, S.crop_val ha]
  exact sup_le (shift_le _ (neg_nonpos.mpr ha)) x.lower

lemma crop_mono (a) : Monotone (S.crop a) :=
  fun _ _ h => cut_mono _ (shift_mono_left _ h)

lemma crop_sup (ha : 0 ≤ a) (x y) : S.crop a (x ⊔ y) = S.crop a x ⊔ S.crop a y := by
  ext
  rw [S.crop_val ha,val_sup,val_sup,shift_sup,S.crop_val ha,S.crop_val ha,
    sup_sup_sup_comm _ S.o _ S.o,sup_idem]

lemma crop_proj (ha : 0 ≤ a) (P : Proj S.W) (x) :
    P.op.img (S.crop a x) = S.crop a (P.op.img x) :=
  P.natural P _ (S.crop_sup ha) (S.crop_le ha _) (S.crop_le ha _) x

lemma crop_crop (ha : 0 ≤ a) (hb : 0 ≤ b) (x) : S.crop a (S.crop b x) = S.crop (a+b) x := by
  ext
  rw [S.crop_val ha,S.crop_val hb,S.crop_val (add_nonneg ha hb),shift_sup,shift_shift,sup_assoc,
    sup_eq_right.mpr (shift_le _ (neg_nonpos.mpr ha)), neg_add_rev]

lemma crop_top (a) : S.crop a ⊤ = S.bar (H-a) := by
  exact congrArg (cut S.span) (shift_shift S.o H (-a))

lemma bar_mono : Monotone S.bar := fun _ _ h => cut_mono _ (shift_mono_right _ h)

lemma bar_val (h : a ∈ Icc 0 H) : (S.bar a).val = shift S.o a := by
  rw [bar,val_cut,line,inf_eq_left.mpr (shift_mono_right _ h.2),
    sup_eq_left.mpr (le_shift _ h.1)]

@[simp] lemma bar_zero : S.bar 0 = ⊥ := by
  ext; rw [S.bar_val ⟨le_rfl,S.pos.le⟩, shift_zero,val_bot]
@[simp] lemma bar_top : S.bar H = ⊤ := by simpa only [sub_zero,S.crop_zero] using (S.crop_top 0).symm

lemma bar_bot (h : a ≤ 0) : S.bar a = ⊥ := le_bot_iff.mp ((S.bar_mono h).trans S.bar_zero.le)

lemma gap_bar (x) (ha : 0 ≤ a) : gap x (S.bar a) = gap x.val (shift S.o a) := by
  rcases le_total a H with h|h
  · rw [← S.gap_val,S.bar_val ⟨ha,h⟩]
  rw [gap_eq_zero.mpr (le_trans (le_top.trans S.bar_top.ge) (S.bar_mono h)),
    gap_eq_zero.mpr (x.upper.trans (shift_mono_right _ h))]

lemma rk_crop (ha : 0 ≤ a) (x) : rk (S.crop a x) = gap x (S.bar a) := by
  rw [rk_eq,S.crop_val ha, S.gap_bar x ha, gap_shift_right, gap_eq]

def density (x : S.W) := rk x / H

lemma density_nonneg (x) : 0 ≤ S.density x :=
  div_nonneg (S.rk_zero ▸ rk_mono (bot_le (a := x))) S.pos.le

lemma density_mul (x) : S.density x * H = rk x := div_mul_cancel₀ _ S.pos.ne'

/-- Displacement from bottom supported on the two endpoints. -/
def Pure (x : S.W) := ∀ a ∈ Icc 0 H, gap x (S.bar a) = S.density x * (H-a)

lemma pure_top : S.Pure ⊤ := by
  intro a ha
  rw [gap,top_inf_eq,density,S.rk_full,rk_eq,S.bar_val ha,rk_shift,S.mass,
    div_self S.pos.ne',one_mul,one_mul,add_sub_cancel_left]

variable {S} {x : S.W}

lemma Pure.crop (h : S.Pure x) (ha : 0 ≤ a) : S.crop a x = x ⊓ S.bar (H-a) := by
  have le := (S.crop_mono a (le_top (a := x)))
  rw [S.crop_top] at le
  rcases le_total a H with he|he
  · apply eq_of_le_of_rk_ge (le_inf (S.crop_le ha _) le)
    have k := h (H-a) ⟨sub_nonneg.mpr he,sub_le_self _ ha⟩
    rw [gap,sub_sub_cancel] at k
    rw [S.rk_crop ha,h a ⟨ha,he⟩,mul_sub, S.density_mul]
    linarith
  rw [S.bar_bot (sub_nonpos.mpr he)] at *
  rw [inf_bot_eq]
  exact le_bot_iff.mp le

lemma Pure.bar (h : S.Pure x) (ht : a ≤ H) :
    x ⊓ S.bar a = S.crop (H-a) x := by rw [h.crop (sub_nonneg.mpr ht),sub_sub_cancel]

lemma Pure.gap_crop (h : S.Pure x) (ha : a ∈ Icc 0 H) (hb : b ∈ Icc 0 H) :
    gap (S.crop (H-a) x) (S.crop (H-b) x) = S.density x * max (a-b) 0 := by
  have mono {a b} (hb : b ≤ H) (le : a ≤ b) : S.crop (H-a) x ≤ S.crop (H-b) x := by
    rw [← h.bar (le.trans hb), ← h.bar hb]
    exact inf_le_inf_left _ (S.bar_mono le)
  have rank {a} (ha : a ∈ Icc 0 H) : rk (S.crop (H-a) x) = S.density x * a := by
    rw [S.rk_crop (sub_nonneg.mpr ha.2),h _ ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩,
      sub_sub_cancel]
  rcases le_total a b with le|le
  · rw [gap_eq_zero.mpr (mono hb.2 le),max_eq_right (sub_nonpos.mpr le),mul_zero]
  rw [gap,inf_eq_right.mpr (mono ha.2 le),rank ha,rank hb,
    max_eq_left (sub_nonneg.mpr le),mul_sub]

end Segment

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
