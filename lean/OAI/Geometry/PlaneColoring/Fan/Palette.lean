module

public import OAI.Geometry.PlaneColoring.Fan.Bits
public import OAI.Geometry.PlaneColoring.PaletteMask

/-! Masks and colors in Fan. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan

def codeC (a : Color) : C := BitVec.ofNat 3 a.val

def color (c : C) : Color :=
  ⟨c.toNat % 6, Nat.mod_lt _ (by decide)⟩

def palette (p : Mask) : Palette := paletteOf p

def mask (p : Palette) : Mask := p.mask

@[simp] lemma color_codeC (a : Color) : color (codeC a) = a := by
  revert a; decide +kernel

lemma codeC_color {c : C} (h : c < 6) : codeC (color c) = c := by
  revert c; decide +kernel

lemma codeC_injective : Function.Injective codeC :=
  Function.LeftInverse.injective color_codeC

lemma codeC_lt (a : Color) : codeC a < 6 := by
  revert a; decide +kernel

@[simp] lemma palette_mask (p : Palette) : palette (mask p) = p := paletteOf_mask p
@[simp] lemma mask_palette (p : Mask) : mask (palette p) = p := mask_paletteOf p

lemma palette_injective : Function.Injective palette := paletteOf_injective

lemma palette_card (p : Mask) : (palette p).card = p.card.toNat := paletteOf_card p

lemma palette_single {c : C} (h : c < 6) : palette (single c) = {color c} := by
  convert paletteOf_maskOne (color c)
  exact congrArg (palette ∘ single) (codeC_color h).symm

lemma palette_pair {a b : C} (ha : a < 6) (hb : b < 6) :
    palette (pair a b) = {color a, color b} := by
  rw [← Finset.singleton_union, ← palette_single ha, ← palette_single hb]
  exact paletteOf_or _ _

lemma Mask.subset_iff (p q : Mask) : p.subset q = true ↔ palette p ⊆ palette q := by
  simp [Mask.subset, palette, paletteOf_subset]

lemma Mask.disj_iff (p q : Mask) : p.disj q = true ↔ Disjoint (palette p) (palette q) := by
  simp [Mask.disj, palette, paletteOf_disjoint]

lemma Mask.has_iff (p : Mask) (c : C) : p.has c = true ↔ c < 6 ∧ color c ∈ palette p := by
  by_cases h : c < 6
  · rw [Mask.has]
    have d : Disjoint (palette p) (palette (single c)) ↔ (p &&& single c) = 0 :=
      paletteOf_disjoint
    rw [bne_iff_ne, Ne, ← d, palette_single h]
    rw [and_iff_right h]; simp
  have z : single c = 0 := by revert c; decide +kernel
  rw [eq_false h]
  simp [Mask.has, z]

end OAI.Geometry.PlaneColoring.Fan
