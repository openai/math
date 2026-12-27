module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut

/-! # The cut of an effective band -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
open SharedCat
open scoped SharedCat.Cut
variable {a b c d : ℝ}

def strip (h : a ≤ b) : Cut Leg := ⟨band a b,band_nonneg.mpr h⟩

@[simp] lemma val_strip (h : a ≤ b) : (strip h).val = band a b := rfl

@[simp] lemma strip_self (a : ℝ) : strip (le_refl a) = 0 :=
  Subtype.ext (band_self _)

@[simp] lemma strip_eq_zero (h : a ≤ b) : strip h = 0 ↔ a = b :=
  Subtype.ext_iff.trans band_eq_zero

lemma strip_add (h : a ≤ b) (k : b ≤ c) :
    strip h + strip k = strip (h.trans k) :=
  Subtype.ext (band_add_band ..)

lemma strip_le_strip (h : a ≤ b) (k : c ≤ d) :
    strip h ≤ strip k ↔ Set.Ico a b ⊆ Set.Ico c d := by
  change (∀ r, band a b r ≤ band c d r) ↔ _
  simp only [Set.subset_def, Set.mem_Ico, band_apply]
  constructor
  · intro g r; specialize g r; grind
  · intro g r; specialize g r; grind

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
