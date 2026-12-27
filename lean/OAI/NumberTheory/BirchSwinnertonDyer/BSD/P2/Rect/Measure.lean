module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs

/-!
Lengths and cuts in a box diagram.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open SharedCat Arc
variable {C : Type*} [Category* C]
variable {P : Type*} [AddCommGroup P] [Lattice P]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

variable [Abelian C] (V : Net (I → P) C)

section
variable [Mass P ℝ]

/-- Product of positive parts of widths. -/
def vol (o : I → ℝ) (B : I → P) : ℝ :=
  ∏ᶠ i, (mass (B i) + o i)⁺

/-- Normalization factor for reference width `b`. -/
def factor (I : Type*) (b : ℝ) : ℝ := ∏ᶠ _ : I, b⁻¹

/-- Rectangular length law with multiplier `c`. -/
def VolumeLaw [Length C] (o : I → ℝ) (c : ℝ) (V : Net (I → P) C) : Prop :=
  ∀ B, len (V.obj B) = c * vol o B

end

/-- Lower one pole. -/
def lower (B : I → P) (i : I) (p : P) : I → P := put i B (B i - p)

omit [Lattice P] in
@[simp] theorem lower_self (B : I → P) (i : I) (p : P) :
    lower B i p i = B i - p := put_self ..

omit [Lattice P] in
@[simp] theorem lower_ne (B : I → P) (i : I) (p : P) {j} (h : j ≠ i) :
    lower B i p j = B j := put_ne _ _ _ h

variable [IsOrderedAddMonoid P]

theorem lower_le (B : I → P) (i : I) {p : P} (hp : 0 ≤ p) :
    lower B i p ≤ B := by
  intro j
  by_cases h : j = i <;> simp [h,hp]

/-- Subobject from lowering one pole. -/
def cut (B : I → P) (i : I) {p : P} (hp : 0 ≤ p) : Subobject (V.obj B) :=
  imageSubobject (V.go (lower_le B i hp))

/-- Subobject from lowering several poles. -/
def cuts (B : I → P) {g : I → P} (hg : 0 ≤ g) : Subobject (V.obj B) :=
  imageSubobject (V.go (show B - g ≤ B from fun i => sub_le_self _ (hg i)))

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
