module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Label
public import OAI.Geometry.Langlands.EF.BV.Arithmetic

/-!
# Trivalent realization: label arithmetic
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

variable {ι : Type} [Finite ι] {n : ℕ}

def subtotal (s : Finset ι) (f : ι → BitVec n) :=
  BitVec.ofNat n (∑ i ∈ s, (f i).toNat)

def bsum (f : ι → BitVec n) :=
  BitVec.ofNat n (∑ᶠ i, (f i).toNat)

lemma ofNat_sum (f : ι → ℕ) :
    BitVec.ofNat n (∑ᶠ i, f i) = bsum (fun i => BitVec.ofNat n (f i)) := by
  classical
  let := Fintype.ofFinite ι
  unfold bsum
  simp only [finsum_eq_sum_of_fintype]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, BitVec.ofNat_add, BitVec.ofNat_add,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, ih]

lemma tc_subtotal (s : Finset ι) :
    TC (s.card * (14*n)) (subtotal (n := n) s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold subtotal
    simp only [Finset.sum_empty]
    tvolume
    simp
  | @insert i s h ih =>
    refine TC.congr (f := fun f => f i + subtotal s f) ?_ ?_
    · tvolume [ih]
      simp only [Finset.card_insert_of_notMem h, add_mul, one_mul, zero_add]
      omega
    · intro f
      rw [subtotal, subtotal, Finset.sum_insert h, BitVec.ofNat_add,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]


@[tv_rule] lemma tc_bsum :
    TC (Nat.card ι * (14*n)) (bsum (ι := ι) (n := n)) := by
  let := Fintype.ofFinite ι
  unfold bsum
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact tc_subtotal _

@[tv_rule] lemma tc_label :
    TC (c.total 20) (fun x : c.Tokens × c.Jobs => c.label x.1 x.2) := by
  simp only [label, tokSum, jobSum, FS.fst_sum, FS.snd_sum, score, work, tokOffset,
    jobOffset, count, BitVec.ofNat_add, ofNat_sum, BitVec.ofNat_toNat]
  tvolume
  tile_grade

end OAI.Geometry.Langlands.EF.Tile.Setup
