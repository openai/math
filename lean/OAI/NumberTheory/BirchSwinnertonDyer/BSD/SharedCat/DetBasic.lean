module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination


@[expose] public section

noncomputable section

universe v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat

variable {C : Type u} [Category.{v} C] [Abelian C]

structure PreDet (P : ObjectProperty C) where
  iso : {X Y : C} → (X ⟶ Y) → ℝ
  ses : {X Y Z : C} → (X ⟶ Y) → (Y ⟶ Z) → ℝ
  iso_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    P.GoodIso f → P.GoodIso g → iso (f ≫ g) = iso f + iso g
  naturality {X Y Z X' Y' Z' : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : P.SES f g) (s' : P.SES f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') [IsIso a] [IsIso b] [IsIso c] :
    a ≫ f' = f ≫ b → b ≫ g' = g ≫ c →
    ses f' g' - ses f g = iso b - iso a - iso c
  /-- Bracketing a length-3 flag, with factors `X`, `A`, `B`. -/
  assoc {X Y Z A V B : C}
    {i : X ⟶ Y} {j : Y ⟶ Z} {k : X ⟶ Z}
    {q : Y ⟶ A} {p : Z ⟶ V} {a : A ⟶ V}
    {b : V ⟶ B} {r : Z ⟶ B} :
    P.SES i q → P.SES j r → P.SES k p → P.SES a b →
    i ≫ j = k → q ≫ a = j ≫ p → p ≫ b = r →
    ses i q + ses j r = ses k p + ses a b

structure Det (P : ObjectProperty C) extends PreDet P where
  grid {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : C}
    {x : X₁ ⟶ X₂} {x' : X₂ ⟶ X₃}
    {y : Y₁ ⟶ Y₂} {y' : Y₂ ⟶ Y₃}
    {z : Z₁ ⟶ Z₂} {z' : Z₂ ⟶ Z₃}
    {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} {c : X₃ ⟶ Y₃}
    {a' : Y₁ ⟶ Z₁} {b' : Y₂ ⟶ Z₂} {c' : Y₃ ⟶ Z₃} :
    P.SES x x' → P.SES y y' → P.SES z z' →
    P.SES a a' → P.SES b b' → P.SES c c' →
    a ≫ y = x ≫ b → b ≫ y' = x' ≫ c →
    a' ≫ z = y ≫ b' → b' ≫ z' = y' ≫ c' →
    ses y y' - ses x x' - ses z z' = ses b b' - ses a a' - ses c c'

variable {P : ObjectProperty C} {X Y Z : C}

namespace PreDet

variable (D : PreDet P)

lemma iso_id (hX : P X) : D.iso (𝟙 X) = 0 := by
  have := D.iso_comp (P.goodIso_id hX) (P.goodIso_id hX)
  rw [Category.id_comp] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

lemma iso_inv {f : X ⟶ Y} [IsIso f] (hf : P.GoodIso f) :
    D.iso (inv f) = -D.iso f :=
  eq_neg_of_add_eq_zero_left (by rw [← D.iso_comp hf.inv hf, IsIso.inv_hom_id, D.iso_id hf.right])

lemma iso_neg_id (hX : P X) : D.iso (-(𝟙 X)) = 0 := by
  have h : P.GoodIso (-(𝟙 X)) := ⟨hX, hX, ⟨-𝟙 X, by simp⟩⟩
  have e := D.iso_comp h h
  rw [Preadditive.neg_comp, Category.id_comp, neg_neg, D.iso_id hX] at e
  linear_combination -e / 2

lemma iso_neg {f : X ⟶ Y} (hf : P.GoodIso f) :
    D.iso (-f) = D.iso f := by
  have h : P.GoodIso (-(𝟙 X)) := ⟨hf.left, hf.left, ⟨-𝟙 X, by simp⟩⟩
  simpa [D.iso_neg_id hf.left] using D.iso_comp h hf

/-- At a zero object: chosen origin minus canonical. -/
def zero (X : C) : ℝ := -D.ses (0 : X ⟶ X) (0 : X ⟶ X)

lemma ses_zero_zero (X : C) : D.ses (0 : X ⟶ X) (0 : X ⟶ X) = -D.zero X :=
  (neg_neg _).symm

/-- Cost of the direct sum. -/
def plus (X Y : C) : ℝ := D.ses (biprod.inl : X ⟶ X ⊞ Y) biprod.snd

lemma ses_id_zero (hX : P X) (hz : IsZero Z) (hZ : P Z) :
    D.ses (𝟙 X) (0 : X ⟶ Z) = -D.zero Z := by
  have s := (P.goodIso_id hX).ses_left hz hZ
  have e := D.assoc s s s ((P.goodIso_id hZ).ses_left hz hZ) (by simp) (by simp) (by simp)
  rw [hz.eq_of_src (𝟙 Z) 0, D.ses_zero_zero] at e
  exact add_left_cancel e

lemma ses_zero_id (hx : IsZero X) (hX : P X) (hY : P Y) :
    D.ses (0 : X ⟶ Y) (𝟙 Y) = -D.zero X := by
  have s := (P.goodIso_id hY).ses_right hx hX
  have e := D.assoc ((P.goodIso_id hX).ses_left hx hX) s s s (by simp) (by simp) (by simp)
  rw [D.ses_id_zero hX hx hX] at e
  exact add_right_cancel e.symm

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ses_of_isZero_right (s : P.SES f g) (hz : IsZero Z) :
    D.ses f g = D.iso f - D.zero Z := by
  have := (s.goodIso_f hz).isIso
  have e := D.naturality ((P.goodIso_id s.left).ses_left hz s.right) s
    (𝟙 X) f (𝟙 Z) (by simp) (by rw [s.zero, zero_comp])
  rw [D.ses_id_zero s.left hz s.right, D.iso_id s.left, D.iso_id s.right] at e
  linear_combination e

lemma ses_of_isZero_left (s : P.SES f g) (hx : IsZero X) :
    D.ses f g = -D.iso g - D.zero X := by
  have := (s.goodIso_g hx).isIso
  have e := D.naturality s ((P.goodIso_id s.right).ses_right hx s.left)
    (𝟙 X) g (𝟙 Z) (by rw [s.zero, comp_zero]) (by simp)
  rw [D.ses_zero_id hx s.left s.right, D.iso_id s.left, D.iso_id s.right] at e
  linear_combination -e

lemma iso_of_isZero (hf : P.GoodIso f) (hx : IsZero X) :
    D.iso f = D.zero Y - D.zero X := by
  have := hf.isIso
  have hy := IsZero.of_iso hx (asIso f).symm
  have e := D.naturality ((P.goodIso_id hf.left).ses_left hx hf.left)
    ((P.goodIso_id hf.right).ses_left hy hf.right) f f f (by simp) (by simp)
  rw [D.ses_id_zero hf.left hx hf.left, D.ses_id_zero hf.right hy hf.right] at e
  linear_combination e

end PreDet

namespace Det

variable (D : Det P)

lemma ses_symm [P.ContainsZero] {i : X ⟶ Z} {j : Y ⟶ Z} {p : Z ⟶ X} {q : Z ⟶ Y}
    (s : P.SES i q) (t : P.SES j p) (hi : i ≫ p = 𝟙 X) (hj : j ≫ q = 𝟙 Y) :
    D.ses i q = D.ses j p := by
  obtain ⟨W, hw, hW⟩ := P.exists_prop_of_containsZero
  have x := P.goodIso_id s.left
  have y := P.goodIso_id s.right
  have e := D.grid (y.ses_right hw hW) s (x.ses_left hw hW)
    (x.ses_right hw hW) t (y.ses_left hw hW)
    (by simp) (by simp [hj]) (by simp [hi]) (by simp)
  rw [D.toPreDet.ses_zero_id hw hW s.left, D.toPreDet.ses_zero_id hw hW s.right,
    D.toPreDet.ses_id_zero s.left hw hW, D.toPreDet.ses_id_zero s.right hw hW] at e
  linear_combination e

lemma ses_inr [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hX : P X) (hY : P Y) :
    D.ses (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst = D.plus X Y :=
  D.ses_symm (P.ses_inr hX hY) (P.ses_inl hX hY) (by simp) (by simp)

/-- Change origins by `w` (new minus old). -/
def shift (w : C → ℝ) : Det P where
  iso {X Y} f := D.iso f + w Y - w X
  ses {X Y Z} f g := D.ses f g + w Y - w X - w Z
  iso_comp hf hg := by rw [D.iso_comp hf hg]; linear_combination
  naturality s t a b c _ _ _ wa wb := by
    linear_combination D.naturality s t a b c wa wb
  assoc s t u v h i j := by linear_combination D.assoc s t u v h i j
  grid s t u x y z a b c d := by linear_combination D.grid s t u x y z a b c d

section
variable (w : C → ℝ)

lemma shift_iso (f : X ⟶ Y) : (D.shift w).iso f = D.iso f + w Y - w X := rfl
lemma shift_ses (f : X ⟶ Y) (g : Y ⟶ Z) :
    (D.shift w).ses f g = D.ses f g + w Y - w X - w Z := rfl

lemma shift_zero (X : C) : (D.shift w).zero X = D.zero X + w X := by
  unfold PreDet.zero
  rw [D.shift_ses]
  linear_combination

lemma shift_plus (X Y : C) :
    (D.shift w).plus X Y = D.plus X Y + w (X ⊞ Y) - w X - w Y := rfl

end

section
variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] {P' : ObjectProperty C'}
  {F : C' ⥤ C} (h : P'.ExactInto P F)
  {X Y Z : C'}

/-- Determinant theory using the lines pulled back from the target. -/
def pullback (h : P'.ExactInto P F) : Det P' where
  iso f := D.iso (F.map f)
  ses f g := D.ses (F.map f) (F.map g)
  iso_comp hf hg := by rw [F.map_comp, D.iso_comp (h.iso hf) (h.iso hg)]
  naturality s t a b c _ _ _ u v :=
    D.naturality (h.ses s) (h.ses t) _ _ _
      (by rw [← F.map_comp, ← F.map_comp, u])
      (by rw [← F.map_comp, ← F.map_comp, v])
  assoc s t u v a b c := D.assoc (h.ses s) (h.ses t) (h.ses u) (h.ses v)
    (by rw [← F.map_comp, a]) (by rw [← F.map_comp, ← F.map_comp, b]) (by rw [← F.map_comp, c])
  grid s t u x y z a b c d := by
    apply D.grid (h.ses s) (h.ses t) (h.ses u) (h.ses x) (h.ses y) (h.ses z) <;>
      rw [← F.map_comp, ← F.map_comp] <;> congr 1

lemma pullback_iso (f : X ⟶ Y) :
    (D.pullback h).iso f = D.iso (F.map f) := rfl
lemma pullback_ses (f : X ⟶ Y) (g : Y ⟶ Z) :
    (D.pullback h).ses f g = D.ses (F.map f) (F.map g) := rfl

lemma pullback_zero [F.PreservesZeroMorphisms] (X : C') :
    (D.pullback h).zero X = D.zero (F.obj X) := by
  rw [PreDet.zero, pullback_ses, F.map_zero]
  rfl

end

end Det

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
