module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment.Sewn

/-!
# A pad to fill out a masked segment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


section
variable {L : Type*} [Lattice L] [Ranked L] [BoundedOrder L] {p j x x' y y' : L}

lemma gap_block_sum (d : Disjoint p j) (a : x ≤ p) (b : y ≤ j)
    (c : x' ≤ p) (e : y' ≤ j) :
    gap (x ⊔ y) (x' ⊔ y') = gap x x' + gap y y' := by
  have rank {x y} (a : x ≤ p) (b : y ≤ j) :
      rk (x ⊔ y) + rk (⊥ : L) = rk x + rk y := by
    simpa [(d.mono a b).eq_bot] using rk_sup_add_rk_inf x y
  rw [gap_eq, gap_eq, gap_eq, sup_sup_sup_comm]
  linarith [rank (sup_le a c) (sup_le b e), rank c e]
end

namespace Segment

open Set RankIcc

variable {H : ℝ} (S : Segment H)

/-- Split a segment into live and pad areas. -/
structure Mask where
  d : S.W
  j : S.W
  split : IsCompl d j
  pure : S.Pure d
  junk : S.Pure j
  pos : 0 < S.density d

/-- Interior price slice of a cut posted at full price. -/
def atPrice (x : S.W) (t) := S.crop (H-t) x

namespace Mask

variable {S} (P : S.Mask)

lemma density : S.density P.d + S.density P.j = 1 := by
  rw [Segment.density,Segment.density,← add_div, ← rk_sup_add_rk_inf,
    P.split.sup_eq_top,P.split.inf_eq_bot,S.rk_zero,S.rk_full,add_zero,
    div_self S.pos.ne']

def pad (x) := x ⊔ P.j

structure Posted (x : S.W) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  le : x ≤ P.d
  floor : S.crop c P.d ≤ x

variable {P} {x x' : S.W} {c c' t u : ℝ}

lemma Posted.padded (h : P.Posted x c) : S.line (H-c) ≤ (P.pad x).val := by
  have lo : S.crop c ⊤ ≤ P.pad x := by
    rw [← P.split.sup_eq_top,S.crop_sup h.nonneg]
    exact sup_le_sup h.floor (S.crop_le h.nonneg _)
  have e := (le_def ..).mp lo
  rw [S.crop_val h.nonneg] at e
  exact (shift_shift S.o H (-c)).ge.trans (le_sup_left.trans e)

lemma Posted.atPrice_pad (h : P.Posted x c) (ht : t ∈ Icc c H) :
    (S.atPrice (P.pad x) t).val = shift (P.pad x).val (-(H-t)) := by
  have le : S.o ≤ shift (P.pad x).val (-(H-t)) := by
    rw [le_shift_iff, neg_neg]; exact (shift_mono_right _ (sub_le_sub_left ht.1 _)).trans h.padded
  rw [atPrice,S.crop_val (sub_nonneg.mpr ht.2),sup_eq_left.mpr le]

lemma Posted.mono (h : P.Posted x c) (le : c ≤ c') : P.Posted x c' where
  nonneg := h.nonneg.trans le
  le := h.le
  floor := by
    rw [← sub_add_cancel c' c, ← S.crop_crop (sub_nonneg.mpr le) h.nonneg]
    exact (S.crop_le (sub_nonneg.mpr le) _).trans h.floor

lemma pad_floor (hc : 0 ≤ c) (le : S.crop c x ≤ x') :
    shift (P.pad x).val (-c) ≤ (P.pad x').val := by
  have g : S.crop c (P.pad x) ≤ P.pad x' := by
    rw [pad,S.crop_sup hc]; exact sup_le_sup le (S.crop_le hc _)
  rw [le_def,S.crop_val hc] at g
  exact le_sup_left.trans g

lemma pad_mono (le : x ≤ x') : P.pad x ≤ P.pad x' := sup_le_sup le le_rfl

lemma cost (hx : P.Posted x c) (hx' : P.Posted x' c') (ht : t ∈ Icc c H)
    (hu : u ∈ Icc c' H) :
    gap (P.pad x).val (shift (P.pad x').val (-(t-u))) =
      gap (S.atPrice x t) (S.atPrice x' u) + S.density P.j * max (t-u) 0 := by
  have a := sub_nonneg.mpr ht.2
  have b := sub_nonneg.mpr hu.2
  rw [← gap_shift_shift _ _ (-(H-t)),shift_shift,
    show -(t-u) + -(H-t) = -(H-u) by ring, ← hx.atPrice_pad ht,
    ← hx'.atPrice_pad hu,S.gap_val]
  unfold atPrice pad
  rw [S.crop_sup a,S.crop_sup b,
    gap_block_sum P.split.disjoint ((S.crop_le a _).trans hx.le)
      (S.crop_le a _) ((S.crop_le b _).trans hx'.le) (S.crop_le b _),
    P.junk.gap_crop ⟨hx.nonneg.trans ht.1,ht.2⟩ ⟨hx'.nonneg.trans hu.1,hu.2⟩]

end Mask

namespace Sewn
variable {L R S : Segment H} (T : Sewn L R S)
    {x x' : L.W} {y y' : R.W} {P : L.Mask} {Q : R.Mask} {c d t u : ℝ}

lemma atPrice_pads (hx : P.Posted x c) (hy : Q.Posted y d) (ht : t ∈ Icc (c+d) H) :
    (S.atPrice (T.zip (P.pad x) (Q.pad y)) t).val =
      shift (T.mul (P.pad x) (Q.pad y)) (-H - (H-t)) := by
  rw [atPrice,T.crop_val (sub_nonneg.mpr ht.2)]
  apply sup_eq_left.mpr
  rw [le_shift_iff]
  refine le_trans ?_ (T.mono hx.padded hy.padded)
  rw [T.line_mul]
  exact shift_mono_right _ (by linarith [ht.1])

def atGap (x : L.W) (y : R.W) (x' : L.W) (y' : R.W) (t u) :=
  gap (S.atPrice (T.zip x y) t) (S.atPrice (T.zip x' y') u)

lemma pad_right (hs : T.SharpOne) (hy : y ≤ Q.d) (hy' : y' ≤ Q.d)
    (ht : t ≤ H) (hu : u ≤ H) :
    T.atGap x (Q.pad y) x' (Q.pad y') t u =
      T.atGap x y x' y' t u +
        gap (L.atPrice x t) (L.atPrice x' u) * R.density Q.j := by
  unfold atGap atPrice Mask.pad
  simp only [← T.crop_left (sub_nonneg.mpr ht),← T.crop_left (sub_nonneg.mpr hu)]
  rw [zip_sup_right,zip_sup_right,gap_block_sum (Q.split.map T.right).disjoint
    ((T.le_right ..).trans (OrderHomClass.mono T.right hy)) (T.le_right ..)
    ((T.le_right ..).trans (OrderHomClass.mono T.right hy')) (T.le_right ..),
    hs.gaps _ _ _ Q.junk]

lemma pad_left (hs : T.swap.SharpOne) (hx : x ≤ P.d) (hx' : x' ≤ P.d)
    (ht : t ≤ H) (hu : u ≤ H) :
    T.atGap (P.pad x) y (P.pad x') y' t u =
      T.atGap x y x' y' t u +
        gap (R.atPrice y t) (R.atPrice y' u) * L.density P.j :=
  T.swap.pad_right hs hx hx' ht hu

lemma cost (hs : T.Sharp) {c' d'}
    (hx : P.Posted x c) (hy : Q.Posted y d)
    (hx' : P.Posted x' c') (hy' : Q.Posted y' d')
    (ht : t ∈ Icc (c+d) H) (hu : u ∈ Icc (c'+d') H) :
    gap (T.mul (P.pad x) (Q.pad y)) (shift (T.mul (P.pad x') (Q.pad y')) (-(t-u))) =
      T.atGap x y x' y' t u +
      gap (L.atPrice x t) (L.atPrice x' u) * R.density Q.j +
      gap (R.atPrice y t) (R.atPrice y' u) * L.density P.j +
      L.density P.j * R.density Q.j * max (t-u) 0 := by
  have a : t ∈ Icc d H := ⟨(le_add_of_nonneg_left hx.nonneg).trans ht.1,ht.2⟩
  have b : u ∈ Icc d' H := ⟨(le_add_of_nonneg_left hx'.nonneg).trans hu.1,hu.2⟩
  rw [← gap_shift_shift _ _ (-H-(H-t)),shift_shift,
    show -(t-u) + (-H-(H-t)) = -H-(H-u) by ring,
    ← T.atPrice_pads hx hy ht, ← T.atPrice_pads hx' hy' hu, S.gap_val, ← atGap,
    T.pad_left hs.2 hx.le hx'.le ht.2 hu.2,
    T.pad_right hs.1 hy.le hy'.le ht.2 hu.2,
    ← R.gap_val (R.atPrice (Q.pad y) t), hy.atPrice_pad a, hy'.atPrice_pad b,
    gap_shift_left,shift_shift,show -(H-u)+ - -(H-t) = -(t-u) by ring,
    Mask.cost hy hy' a b]
  ring

end Sewn
end Segment

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
