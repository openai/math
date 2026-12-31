module

public import OAI.Geometry.PlaneColoring.LocalPalettes
public import OAI.Geometry.PlaneColoring.PaletteMaskOperations

/-! Encoding palettes by six-bit masks. -/

@[expose] public section

namespace OAI.Geometry.PlaneColoring

def paletteOf (m : BitVec 6) : Palette :=
  Finset.univ.filter (fun i => m.getLsbD i.val)

def Palette.mask (p : Palette) : BitVec 6 :=
  BitVec.ofBoolListLE (List.ofFn (fun i : Fin 6 => decide (i ∈ p)))

variable {m n : BitVec 6} {p q : Palette} {i : Color}

lemma mem_paletteOf : i ∈ paletteOf m ↔ m.getLsbD i.val = true := by
  simp [paletteOf]

lemma Palette.getLsbD_mask : p.mask.getLsbD i.val = decide (i ∈ p) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 6 => decide (i ∈ p)))).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

@[simp]
lemma paletteOf_mask (p : Palette) : paletteOf p.mask = p := by
  ext i
  rw [mem_paletteOf, Palette.getLsbD_mask, decide_eq_true_eq]

@[simp]
lemma mask_paletteOf (m : BitVec 6) : (paletteOf m).mask = m := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Color := ⟨j, hj⟩
  change (paletteOf m).mask.getLsbD i.val = m.getLsbD i.val
  rw [Palette.getLsbD_mask]
  simp [mem_paletteOf]

lemma paletteOf_injective : Function.Injective paletteOf :=
  Function.LeftInverse.injective mask_paletteOf

lemma Palette.mask_injective : Function.Injective mask :=
  Function.LeftInverse.injective paletteOf_mask

lemma paletteOf_zero : paletteOf 0 = ∅ := by decide

lemma paletteOf_full : paletteOf 63 = Finset.univ := by decide

lemma paletteOf_and (m n : BitVec 6) :
    paletteOf (m &&& n) = paletteOf m ∩ paletteOf n := by
  ext i; simp [mem_paletteOf]

lemma paletteOf_or (m n : BitVec 6) :
    paletteOf (m ||| n) = paletteOf m ∪ paletteOf n := by
  ext i; simp [mem_paletteOf]

lemma paletteOf_not (m : BitVec 6) :
    paletteOf (~~~m) = (paletteOf m)ᶜ := by
  ext i; simp [mem_paletteOf, i.isLt]

lemma paletteOf_subset : paletteOf m ⊆ paletteOf n ↔ (m &&& n) = m := by
  rw [← paletteOf_injective.eq_iff, paletteOf_and, Finset.inter_eq_left]

lemma paletteOf_disjoint : Disjoint (paletteOf m) (paletteOf n) ↔ (m &&& n) = 0 := by
  rw [← paletteOf_injective.eq_iff, paletteOf_and, paletteOf_zero, Finset.disjoint_iff_inter_eq_empty]

lemma paletteOf_card (m : BitVec 6) : (paletteOf m).card = (maskCount m).toNat := by
  revert m
  decide +kernel

lemma paletteOf_maskOne (i : Color) :
    paletteOf (maskOne (BitVec.ofNat 3 i.val)) = {i} := by
  revert i
  decide +kernel

namespace Palette

lemma mask_empty : mask ∅ = 0 :=
  paletteOf_injective (by rw [paletteOf_mask, paletteOf_zero])

lemma mask_univ : mask Finset.univ = 63 :=
  paletteOf_injective (by rw [paletteOf_mask, paletteOf_full])

lemma mask_singleton (i : Color) : mask {i} = maskOne (BitVec.ofNat 3 i.val) :=
  paletteOf_injective (by rw [paletteOf_mask, paletteOf_maskOne])

lemma mask_inter (p q : Palette) : mask (p ∩ q) = p.mask &&& q.mask :=
  paletteOf_injective (by simp [paletteOf_and])

lemma mask_union (p q : Palette) : mask (p ∪ q) = p.mask ||| q.mask :=
  paletteOf_injective (by simp [paletteOf_or])

lemma mask_compl (p : Palette) : mask pᶜ = ~~~p.mask :=
  paletteOf_injective (by simp [paletteOf_not])

end Palette
end OAI.Geometry.PlaneColoring
