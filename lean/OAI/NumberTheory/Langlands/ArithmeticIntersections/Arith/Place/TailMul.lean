module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailUnit

/-!
# Tail projection preserves tensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

def tailMul (d : ℝ) (X Y : R.C) :
    IsoA (v.tail d X ⊗ₒ v.tail d Y) (v.tail d (X ⊗ₒ Y)) :=
  ((v.isTail_cut d X).tensor (v.isTail_cut d Y)).iso (v.isTail_cut d _)

@[simp] theorem cut_tailMul (d : ℝ) (X Y : R.C) :
    v.cutTail d X ⊗ₐ v.cutTail d Y ≫ₐ (v.tailMul d X Y).hom =
      v.cutTail d (X ⊗ₒ Y) := IsTail.iso_hom ..

@[simp] theorem cut_tailMul_inv (d : ℝ) (X Y : R.C) :
    v.cutTail d (X ⊗ₒ Y) ≫ₐ (v.tailMul d X Y).inv =
      v.cutTail d X ⊗ₐ v.cutTail d Y := IsTail.iso_inv ..

theorem tailDrop_mul {d e : ℝ} (h : d ≤ e) (X Y : R.C) :
    v.tailDrop h X ⊗ₐ v.tailDrop h Y ≫ₐ (v.tailMul d X Y).hom =
      (v.tailMul e X Y).hom ≫ₐ v.tailDrop h (X ⊗ₒ Y) := by
  apply ((v.isTail_cut e X).tensor (v.isTail_cut e Y)).epic.cancel.mp
  simp [← Mor.seq_assoc, tMap_seq_tMap]

@[instance_reducible] def tailST (d : ℝ) : STFun R.C R.C where
  toAF := v.tail d
  mul := v.tailMul d
  mul_nat f g := by
    apply ((v.isTail_cut d _).tensor (v.isTail_cut d _)).epic.cancel.mp
    rw [raₐ% tMap_seq_tMap, ← v.cutTail_nat, ← v.cutTail_nat, tMap_seq, Mor.seq_assoc,
      v.cut_tailMul, raₐ% (v.cut_tailMul d _ _), v.cutTail_nat]
  assoc X Y Z := by
    apply (((v.isTail_cut d X).tensor (v.isTail_cut d Y)).tensor
      (v.isTail_cut d Z)).epic.cancel.mp
    rw [raₐ% tMap_seq_tMap, v.cut_tailMul, Mor.seq_aid, raₐ% (v.cut_tailMul _ _ _),
      ← v.cutTail_nat, raₐ% tAssoc_nat, raₐ% tMap_seq_tMap, Mor.seq_aid,
      v.cut_tailMul, v.cut_tailMul]
  braid X Y := by
    apply ((v.isTail_cut d _).tensor (v.isTail_cut d _)).epic.cancel.mp
    rw [raₐ% (v.cut_tailMul _ _ _), ← v.cutTail_nat, raₐ% tBraid_nat, v.cut_tailMul]

theorem tailMul_runit (d : ℝ) (X : R.C) :
    v.tailUnit d (v.tail d X) ≫ₐ (v.tailMul d X (tUnit R.C)).hom ≫ₐ
      (v.tail d).map (tRUnit X).hom = aid _ := by
  apply (v.cutTail_epic d X).cancel.mp
  rw [raₐ% (v.tailUnit_nat d _), tailUnit, Mor.seq_assoc, raₐ% wl_seq_wr,
    raₐ% (v.cut_tailMul _ _ _), ← v.cutTail_nat, IsoA.inv_hom_seq, Mor.seq_aid]

theorem tailMul_lunit (d : ℝ) (X : R.C) :
    (v.tailUnit d (v.tail d X) ≫ₐ (tBraid _ _).hom) ≫ₐ
      (v.tailMul d (tUnit R.C) X).hom ≫ₐ
      (v.tail d).map (tLUnit X).hom = aid _ := by
  apply (v.cutTail_epic d X).cancel.mp
  rw [Mor.seq_assoc (v.tailUnit ..), raₐ% (v.tailUnit_nat d _),
    raₐ% tBraid_nat, raₐ% (v.tailUnit_braid _ _), raₐ% wr_seq_wl,
    raₐ% (v.cut_tailMul _ _ _), ← v.cutTail_nat, IsoA.inv_hom_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
