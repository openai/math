module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs

/-! Sheets indexed by poles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory SharedCat

universe v u

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- A one-axis sheet. We specify its length properties separately. -/
abbrev Wire := Sheet Pole C

/-- A sheet on two axes. -/
abbrev PairSheet := Sheet (Pole × Pole) C

/-- A sheet on any number of axes. -/
abbrev RectSheet (ι : Type*) (C : Type u) [Category.{v} C] [Abelian C] :=
  Sheet (ι → Pole) C

namespace Wire

variable {C} [Length C]

/-- Length law in the unit normalization. -/
def Standard (W : Wire C) : Prop :=
  ∀ p, len (W.obj p) = p.width⁺

/-- Length law with a factor. -/
def HasLengths (W : Wire C) (r : ℝ) : Prop :=
  ∀ p, len (W.obj p) = r * p.width⁺

/-- Local version. -/
def HasLengthsBelow (W : Wire C) (r : ℝ) (p : Pole) : Prop :=
  ∀ q ≤ p, len (W.obj q) = r * q.width⁺

variable {W : Wire C} {r : ℝ}

lemma standard_iff : W.Standard ↔ W.HasLengths 1 := by
  simp only [Standard, HasLengths, one_mul]

lemma Standard.hasLengths (h : W.Standard) : W.HasLengths 1 := standard_iff.mp h


lemma HasLengths.below (h : W.HasLengths r) (p) : W.HasLengthsBelow r p :=
  fun q _ => h q

lemma Standard.below (h : W.Standard) (p) : W.HasLengthsBelow 1 p := h.hasLengths.below p

lemma HasLengthsBelow.mono {p q} (h : W.HasLengthsBelow r p) (hle : q ≤ p) :
    W.HasLengthsBelow r q := fun s hs => h s (hs.trans hle)

end Wire

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
