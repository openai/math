module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment.Offer

/-!
# Gluing along a bid table
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


namespace Segment
open Finset

variable {H M : ℝ} {F : Type} [Fintype F] {S L R : Segment H} {c d : ℝ}

/-- Finite pricing data in a segment. -/
structure Leaf (F : Type) (S : Segment H) (c : ℝ) where
  nonneg : 0 ≤ c
  mask : S.Mask
  flag : F → S.W
  pure i : S.Pure (flag i)
  le i : flag i ≤ mask.d
  price : F → ℝ
  good i : 0 ≤ price i
  win : ∃ i, price i ≤ c ∧ flag i = mask.d

namespace Leaf
variable (A : Leaf F S c)

def part (t : ℝ) (i) := A.flag i ⊓ S.bar (t - A.price i)

def base (t) := univ.sup (A.part t)

lemma mono : Monotone A.base := fun _ _ le =>
  sup_mono_fun fun _ _ => inf_le_inf_left _ (S.bar_mono (sub_le_sub_right le _))

lemma posted : A.mask.Posted (A.base H) c where
  nonneg := A.nonneg
  le := Finset.sup_le fun _ _ => inf_le_left.trans (A.le _)
  floor := by
    obtain ⟨i,le,hi⟩ := A.win
    rw [A.mask.pure.crop A.nonneg, ← hi]
    have h : _ ≤ A.part H i := inf_le_inf_left _ (S.bar_mono (sub_le_sub_left le H))
    exact h.trans (le_sup (mem_univ i))

omit [Fintype F] in
lemma part_eq {t} (ht : t ≤ H) (i) :
    A.part t i = S.crop (H-t + A.price i) (A.flag i) := by
  rw [part, (A.pure _).bar ((sub_le_self t (A.good i)).trans ht)]
  congr 2; ring

omit [Fintype F] in
lemma map_join {X Y : Type*} [SemilatticeSup X] [OrderBot X]
    [SemilatticeSup Y] [OrderBot Y]
    (f : X → Y) (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hb : f ⊥ = ⊥) (s : Finset F) (g : F → X) :
    f (s.sup g) = s.sup fun i => f (g i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

lemma crop_base {a t} (ha : 0 ≤ a) (ht : t ≤ H) :
    S.crop a (A.base t) = A.base (t-a) := by
  rw [base,map_join _ (S.crop_sup ha) (le_bot_iff.mp (S.crop_le ha _))]
  refine sup_congr rfl fun i _ => ?_
  rw [part_eq _ ht,part_eq _ ((sub_le_self _ ha).trans ht),
    S.crop_crop ha (add_nonneg (sub_nonneg.mpr ht) (A.good i))]
  ring_nf

/-- Submitted endomorphism for a leaf. -/
structure Overlay where
  e : End S.W
  holds t i : e.Fix (A.part t i)
  crop {a} (ha : 0 ≤ a) (x) : S.crop a (e.img x) = e.img (S.crop a x)

namespace Overlay
variable {A} (q : A.Overlay)

def clip (M t) := q.e.img (A.base t) ⊔ A.base (t-M)

lemma crop_clip (hM : 0 ≤ M) {a t} (ha : 0 ≤ a) (ht : t ≤ H) :
    S.crop a (q.clip M t) = q.clip M (t-a) := by
  rw [clip,S.crop_sup ha,q.crop ha,A.crop_base ha ht,A.crop_base ha ((sub_le_self _ hM).trans ht),
    sub_right_comm]; rfl

def offer (hM : 0 ≤ M) : Offer S M c where
  mask := A.mask
  p := A.base H
  q := q.clip M H
  nonneg := hM
  posted := A.posted
  le := by
    refine sup_le ?_ (A.mono (sub_le_self _ hM))
    rw [base,map_join _ q.e.img_sup q.e.img_bot]
    exact sup_mono_fun fun i _ => q.holds H i
  floor := by rw [A.crop_base hM le_rfl]; exact le_sup_right

end Overlay
end Leaf
end Segment

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
