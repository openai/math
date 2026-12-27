module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Splittings

The functors used here are on the poset of boxes with arbitrary poles, not necessarily
of nonnegative width.
-/

namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ]
variable {r p q z : P} {i : I} {D E F : Box I r}

/-- The unary split at `p` into summands `q` and `z`. -/
structure UnarySplit (p q z : P) : Prop where
  sup_eq : q ⊔ z = p
  zero : mass (q ⊓ z) = (0 : ℝ)

/-- A split along the `i` axis. -/
structure Split (i : I) (D E F : Box I r) : Prop where
  unary : UnarySplit (D i) (E i) (F i)
  left_off (j : I) : j ≠ i → E j = D j
  right_off (j : I) : j ≠ i → F j = D j

lemma UnarySplit.left (h : UnarySplit p q z) : q ≤ p := h.sup_eq ▸ le_sup_left
lemma UnarySplit.right (h : UnarySplit p q z) : z ≤ p := h.sup_eq ▸ le_sup_right

lemma UnarySplit.symm (h : UnarySplit p q z) : UnarySplit p z q :=
  ⟨by rw [sup_comm, h.sup_eq], by rw [inf_comm, h.zero]⟩

lemma Split.symm (h : Split i D E F) : Split i D F E :=
  ⟨h.unary.symm, h.right_off, h.left_off⟩

lemma Split.left (h : Split i D E F) : E ≤ D := by
  intro j
  by_cases hj : j = i
  · rw [hj]; exact h.unary.left
  · exact le_of_eq (h.left_off j hj)

lemma Split.right (h : Split i D E F) : F ≤ D := h.symm.left

lemma UnarySplit.update (h : UnarySplit p q z) (D : Box I r) (i : I) :
    Split i (D.update i p) (D.update i q) (D.update i z) :=
  ⟨by simpa, fun _ hj => by simp [hj], fun _ hj => by simp [hj]⟩

open Preadditive
variable {C : Type*} [Category C] [Preadditive C]

/-- The indicated injections belong to a direct sum decomposition. -/
def IsSum {X Y Z : C} (l : X ⟶ Z) (r : Y ⟶ Z) : Prop :=
  ∃ (p : Z ⟶ X) (q : Z ⟶ Y),
    l ≫ p = 𝟙 _ ∧ l ≫ q = 0 ∧ r ≫ p = 0 ∧ r ≫ q = 𝟙 _ ∧ p ≫ l + q ≫ r = 𝟙 _

namespace IsSum

variable {X Y Z T : C} {l : X ⟶ Z} {r : Y ⟶ Z}

def fst (h : IsSum l r) : Z ⟶ X := h.choose

@[reassoc] lemma left_fst (h : IsSum l r) : l ≫ h.fst = 𝟙 _ :=
  h.choose_spec.choose_spec.1

@[reassoc] lemma right_fst (h : IsSum l r) : r ≫ h.fst = 0 :=
  h.choose_spec.choose_spec.2.2.1

lemma ext (h : IsSum l r) {f g : Z ⟶ T} (hl : l ≫ f = l ≫ g) (hr : r ≫ f = r ≫ g) :
    f = g := by
  obtain ⟨p, q, _, _, _, _, e⟩ := h
  rw [← Category.id_comp f, ← Category.id_comp g, ← e]
  rw [add_comp, add_comp, Category.assoc, Category.assoc, hl, hr,
    Category.assoc, Category.assoc]

end IsSum

variable (V : Box I r ⥤ C)

/-- Notation for the inclusion arrow. -/
abbrev inc (V : Box I r ⥤ C) (h : D ≤ E) := V.map (homOfLE h)

omit [Preadditive C] [AddCommGroup P] [Mass P ℝ] in
@[simp] lemma inc_id (D : Box I r) : inc V (le_refl D) = 𝟙 _ := V.map_id D

omit [Preadditive C] [AddCommGroup P] [Mass P ℝ] in
@[reassoc] lemma inc_trans (h : D ≤ E) (h' : E ≤ F) :
    inc V h ≫ inc V h' = inc V (h.trans h') := (V.map_comp _ _).symm

/-- Binary splitting property. -/
class Binary : Prop where
  vanishes (D : Box I r) (i : I) (h : mass (D i) ≤ (0 : ℝ)) : IsZero (V.obj D)
  split {i : I} {D E F : Box I r} (h : Split i D E F) : IsSum (inc V h.left) (inc V h.right)

variable [Binary V]

namespace Split

lemma ext (h : Split i D E F) {X : C} {f g : V.obj D ⟶ X}
    (hl : inc V h.left ≫ f = inc V h.left ≫ g)
    (hr : inc V h.right ≫ f = inc V h.right ≫ g) :
    f = g := (Binary.split h).ext hl hr

/-- Projection onto the first summand. -/
def proj (h : Split i D E F) : V.obj D ⟶ V.obj E :=
  (Binary.split h).fst

@[reassoc] lemma left_proj (h : Split i D E F) : inc V h.left ≫ h.proj V = 𝟙 _ :=
  (Binary.split h).left_fst

@[reassoc] lemma right_proj (h : Split i D E F) : inc V h.right ≫ h.proj V = 0 :=
  (Binary.split h).right_fst

lemma add_proj (h : Split i D E F) :
    h.proj V ≫ inc V h.left + h.symm.proj V ≫ inc V h.right = 𝟙 _ := by
  refine h.ext V ?_ ?_
  · rw [comp_add, h.left_proj_assoc V, h.symm.right_proj_assoc V,
      zero_comp, add_zero, Category.comp_id]
  · rw [comp_add, h.right_proj_assoc V, h.symm.left_proj_assoc V,
      zero_comp, zero_add, Category.comp_id]

@[reassoc]
lemma proj_inc {j D' E' F'} (h : Split i D E F) (h' : Split j D' E' F')
    (u : D ≤ D') (l : E ≤ E') (r : F ≤ F') :
    h.proj V ≫ inc V l = inc V u ≫ h'.proj V := by
  refine h.ext V ?_ ?_
  · rw [h.left_proj_assoc V, inc_trans_assoc,
      ← inc_trans_assoc V l h'.left, h'.left_proj V, Category.comp_id]
  · rw [h.right_proj_assoc V, inc_trans_assoc,
      ← inc_trans_assoc V r h'.right, h'.right_proj V, comp_zero, zero_comp]

variable {V} {W : Box I r ⥤ C} [Binary W]

@[reassoc]
lemma proj_natural (h : Split i D E F) (f : V ⟶ W) :
    h.proj V ≫ f.app E = f.app D ≫ h.proj W := by
  refine h.ext V ?_ ?_
  · rw [h.left_proj_assoc V, inc, f.naturality_assoc]
    rw [show W.map (homOfLE h.left) ≫ h.proj W = _ from h.left_proj W, Category.comp_id]
  · rw [h.right_proj_assoc V, inc, f.naturality_assoc]
    rw [show W.map (homOfLE h.right) ≫ h.proj W = _ from h.right_proj W, comp_zero, zero_comp]

end Split

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
