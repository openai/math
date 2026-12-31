module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
public import OAI.NumberTheory.Langlands.Prism.PrismBill
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Transport of intersections through pairing

Assume `Bills` for a score pairing p and two prisms, i.e. agreement
of length-of-intersection between each paired cut and paired
nonnegative flag under specialization, up to ratio r.
Then comparisons of specialized flags transfer, and any uniform bound
on intersection excess (all window durations) transfers with ratio r.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

variable {L M : Type}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {p : ScorePair L M}

lemma cut.exists_nonneg {u : L} {v : M} (h : p.cut u v) :
    ∃ x y, p.rel x y ∧ x.gt 0 = u ∧ y.gt 0 = v ∧ 0 ≤ x ∧ 0 ≤ y := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  exact ⟨_, _, h.sup p.zero, by simp [Score.zero_def], by simp [Score.zero_def],
    le_sup_right, le_sup_right⟩

namespace Bills

variable {X : Type*} {Y : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
    [Lattice Y] [Ranked Y] [BT Y] [RankCC Y] {e : Y}
    {R : Prism L o} {S : Prism M e}
    {F G : Score L} {F' G' : Score M} {b x u v : L} {b' x' u' v' : M}
    (h : p.Bills R.bill S.bill)
include h

lemma into_iff (hF : p.rel F F') (hu : p.cut u u') :
    R.Into F u ↔ S.Into F' u' := by
  rw [← R.into_sup_zero_iff, ← S.into_sup_zero_iff]
  have hs := hF.sup p.zero
  rw [R.into_iff_bill hs.bounded.1 le_sup_right,
    S.into_iff_bill hs.bounded.2 le_sup_right,
    h hs le_sup_right hu, h hs le_sup_right p.top, mul_right_inj' p.pos.ne']

lemma alsoInto_iff (hx : p.cut x x') (hF : p.rel F F') (hu : p.cut u u') :
    R.AlsoInto x F u ↔ S.AlsoInto x' F' u' := by
  obtain ⟨_,_,hZ,rfl,rfl⟩ := hx
  rw [R.alsoInto_iff, S.alsoInto_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => h.into_iff ((hZ.scale _).sup hF) hu

lemma send_le_send_iff (hF : p.rel F F') (hG : p.rel G G') :
    R.send F ≤ R.send G ↔ S.send F' ≤ S.send G' := by
  rw [R.send_le_iff_into hF.bounded.1 hG.bounded.1,
    S.send_le_iff_into hF.bounded.2 hG.bounded.2]
  exact forall_congr' fun s => h.into_iff (hF.shift _) (hG.gt s)

lemma send_eq_send_iff (hF : p.rel F F') (hG : p.rel G G') :
    R.send F = R.send G ↔ S.send F' = S.send G' := by
  rw [le_antisymm_iff, h.send_le_send_iff hF hG, h.send_le_send_iff hG hF, ← le_antisymm_iff]

lemma billBound_iff (hx : p.cut x x') (hu : p.cut u u') (hv : p.cut v v')
    (hle : u ≤ v) (C : ℝ) :
    R.BillBound x u v C ↔ S.BillBound x' u' v' (p.ratio * C) := by
  obtain ⟨Z,_,hZ,rfl,rfl,h₁,h₂⟩ := hx.exists_nonneg
  rw [Prism.billBound_iff hle hZ.bounded.1 h₁,
    Prism.billBound_iff ((hu.le hv).mp hle) hZ.bounded.2 h₂]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  have nn : 0 ≤ Z.scale a := by
    obtain ⟨H,_,hH⟩ := hZ.bounded.1.exists_inRange
    simpa only [Score.zero_def, mul_zero] using
      ((show Z.InRange 0 H from ⟨h₁,hH.2⟩).scale' a).1
  rw [h (hZ.scale _) nn hv, h (hZ.scale _) nn hu, ← mul_sub,
    mul_le_mul_iff_right₀ p.pos]

lemma crossBound_iff (hb : p.cut b b') (hu : p.cut u u') (hv : p.cut v v')
    (hbu : b ≤ u) (hbv : b ≤ v) (C : ℝ) :
    R.CrossBound b u v C ↔ S.CrossBound b' u' v' (p.ratio * C) := by
  rw [R.crossBound_iff hbu, S.crossBound_iff ((hb.le hu).mp hbu)]
  exact h.billBound_iff hu hb hv hbv _

lemma strip_disjoint_iff (hu : p.cut u u') (hv : p.cut v v') :
    (∀ t, 0 ≤ t → R.strip 0 t u ⊓ R.strip 0 t v = o) ↔
    ∀ t, 0 ≤ t → S.strip 0 t u' ⊓ S.strip 0 t v' = e := by
  rw [← R.crossBound_bot_iff, h.crossBound_iff p.bot hu hv bot_le bot_le,
    mul_zero, S.crossBound_bot_iff]

/-- Approximate crossing transferred from a gap bound. -/
lemma gap_strip_le (hF : p.rel F F') (hn : 0 ≤ F)
    (hG : G.Bounded) (hm : 0 ≤ G) (hu : p.cut u u') (hgu : G.gt 0 ≤ u) (t : ℝ) (ht : 0 ≤ t) :
    gap (S.strip 0 t (F'.ge t)) (S.strip 0 t u') ≤ p.ratio * gap (R.send F) (R.send G) := by
  refine (S.gap_strip_le_bill hF.bounded.2 ((p.zero.le hF).mp hn) u' t ht).trans ?_
  rw [h hF hn hu, h hF hn p.top, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (R.bill_sub_le_gap hF.bounded.1 hn hG hm u hgu) p.pos.le

end Bills
end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair
