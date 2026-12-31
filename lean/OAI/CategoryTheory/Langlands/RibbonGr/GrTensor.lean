module
public import OAI.CategoryTheory.Langlands.RibbonGr.Gr
public import OAI.CategoryTheory.Langlands.TensorBiadditivity
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import Mathlib.Data.Finset.NAry

/-! # Convolution on ℝ-gradings -/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D]

namespace Decomp

variable {X Y Z W X' Y' : C} (A : Decomp X) (B : Decomp Y)

theorem ext_two {f g : Mor (X ⊗ₒ Y) W} (h : ∀ i ∈ A.supp, ∀ j ∈ B.supp,
    A.p i ⊗ₐ B.p j ≫ₐ f = A.p i ⊗ₐ B.p j ≫ₐ g) : f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← tMap_aid, ← A.sum (by rfl), ← B.sum (by rfl)]
  simp only [sum_tMap]
  simp only [tMap_sum, Mor.sum_seq]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h i hi j hj

theorem ext_three (T : Decomp Z) {f g : Mor ((X ⊗ₒ Y) ⊗ₒ Z) W}
    (h : ∀ i j k, (A.p i ⊗ₐ B.p j) ⊗ₐ T.p k ≫ₐ f = (A.p i ⊗ₐ B.p j) ⊗ₐ T.p k ≫ₐ g) :
    f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← tMap_aid, ← tMap_aid,
    ← A.sum (by rfl), ← B.sum (by rfl), ← T.sum (by rfl)]
  simp only [sum_tMap, tMap_sum, Mor.sum_seq, h]

def conv (k : ℝ) : Mor (X ⊗ₒ Y) (X ⊗ₒ Y) :=
  ∑ i ∈ A.supp, A.p i ⊗ₐ B.p (k - i)

theorem conv_in (i j k : ℝ) :
    A.p i ⊗ₐ B.p j ≫ₐ A.conv B k = if i + j = k then A.p i ⊗ₐ B.p j else 0 := by
  by_cases hi : i ∈ A.supp
  · rw [conv, Mor.seq_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [tMap_seq_tMap, A.orth, B.orth, ite_eq_left rfl]
      simp only [eq_sub_iff_add_eq']
      split <;> simp
    · intro l _ hl
      rw [tMap_seq_tMap, A.orth, ite_eq_right (Ne.symm hl), zero_tMap]
  · have : A.p i = 0 := not_not.mp (mt A.mem_supp.mpr hi)
    simp [this]

def tensor : Decomp (X ⊗ₒ Y) where
  p := A.conv B
  orth k l := by
    apply A.ext_two B
    intro i _ j _
    rw [← Mor.seq_assoc, conv_in]
    by_cases h : i + j = k
    · subst k; simp only [ite_true, conv_in]
      split <;> simp [conv_in]
    · rw [ite_eq_right h]; split <;> simp [conv_in, h]
  exists_sum := by
    refine ⟨Finset.image₂ (· + ·) A.supp B.supp, ?_⟩
    apply A.ext_two B
    intro i hi j hj
    have h : i + j ∈ Finset.image₂ (· + ·) A.supp B.supp := Finset.mem_image₂_of_mem hi hj
    simp [Mor.seq_sum, conv_in, h]

def Has (f : Mor X' X) (i : ℝ) : Prop := f ≫ₐ A.p i = f

omit [Tensor C] in
theorem has (i : ℝ) : A.Has (A.p i) i := by simp [Has, orth]

variable {A B} {f : Mor X' X} {g : Mor Y' Y} {i j : ℝ}

theorem Has.ten (hf : A.Has f i) (hg : B.Has g j) : (A.tensor B).Has (f ⊗ₐ g) (i + j) := by
  change f ⊗ₐ g ≫ₐ A.conv B (i+j) = _
  rw [← hf, ← hg, tMap_seq, Mor.seq_assoc, conv_in, ite_eq_left rfl]

section
omit [Tensor C]
theorem Has.pre (hf : A.Has f i) (a : Mor W X') : A.Has (a ≫ₐ f) i := by
  rw [Has, Mor.seq_assoc, hf]

theorem Has.post (hf : A.Has f i) (a : Mor X Y) (ha : a ∈ A.hom B) :
    B.Has (f ≫ₐ a) i := by
  rw [Has, Mor.seq_assoc, ← ha, ← Mor.seq_assoc, hf]

theorem Has.formula (hf : A.Has f i) (k : ℝ) : f ≫ₐ A.p k = if i = k then f else 0 := by
  rw [← hf, Mor.seq_assoc, orth]
  split <;> simp

theorem test (hf : A.Has f i) {a : Mor X Y} (ha : B.Has (f ≫ₐ a) i) (k : ℝ) :
    f ≫ₐ A.p k ≫ₐ a = f ≫ₐ a ≫ₐ B.p k := by
  rw [← Mor.seq_assoc, hf.formula, ← Mor.seq_assoc, ha.formula]
  split <;> simp

theorem single_support (h : i ∈ (Decomp.single X j).supp) : i = j := by
  by_contra h'
  exact ((Decomp.single X j).mem_supp.mp h) (ite_eq_right (Ne.symm h'))

end
variable (A B)

theorem map_hom {A' : Decomp X'} {B' : Decomp Y'}
    (hf : f ∈ A'.hom A) (hg : g ∈ B'.hom B) :
    f ⊗ₐ g ∈ (A'.tensor B').hom (A.tensor B) := by
  intro k
  apply A'.ext_two B'
  intro i _ j _
  apply test ((A'.has i).ten (B'.has j))
  rw [tMap_seq_tMap]
  exact ((A'.has i).post _ hf).ten ((B'.has j).post _ hg)

theorem assoc_hom (T : Decomp Z) :
    (tAssoc X Y Z).hom ∈ ((A.tensor B).tensor T).hom (A.tensor (B.tensor T)) := by
  intro l
  apply A.ext_three B T
  intro i j k
  apply test (((A.has i).ten (B.has j)).ten (T.has k))
  rw [tAssoc_nat, add_assoc]
  exact ((A.has i).ten ((B.has j).ten (T.has k))).pre _

theorem braid_hom : (tBraid X Y).hom ∈ (A.tensor B).hom (B.tensor A) := by
  intro l
  apply A.ext_two B
  intro i _ j _
  apply test ((A.has i).ten (B.has j))
  rw [tBraid_nat, add_comm i j]
  exact ((B.has j).ten (A.has i)).pre _

theorem left_hom : (tLUnit X).hom ∈ ((single _ 0).tensor A).hom A := by
  intro l
  apply ext_two (single _ 0) A
  intro i hi j _
  obtain rfl := single_support hi
  apply test ((has _ _).ten (A.has j))
  rw [show (single (tUnit C) 0).p 0 = aid _ from ite_eq_left rfl, tLUnit_nat, zero_add]
  exact (A.has j).pre _

theorem right_hom : (tRUnit X).hom ∈ (A.tensor (single _ 0)).hom A := by
  intro l
  apply ext_two A (single _ 0)
  intro i _ j hj
  obtain rfl := single_support hj
  apply test ((A.has i).ten (has _ _))
  rw [show (single (tUnit C) 0).p 0 = aid _ from ite_eq_left rfl, tRUnit_nat, add_zero]
  exact (A.has i).pre _

theorem mul_hom (F : TFun C D) :
    (F.mul X Y).hom ∈ ((A.map F.toAF).tensor (B.map F.toAF)).hom ((A.tensor B).map F.toAF) := by
  intro l
  apply (A.map F.toAF).ext_two (B.map F.toAF)
  intro i _ j _
  apply test ((has _ _).ten (has _ _))
  change Has _ (F.map (A.p i) ⊗ₐ F.map (B.p j) ≫ₐ _) _
  rw [F.mul_nat]
  apply Has.pre
  change F.map _ ≫ₐ F.map _ = _
  rw [← F.map_seq, (A.has i).ten (B.has j)]

end Decomp

@[instance_reducible] def star (X Y : Gr C) : Gr C :=
  ⟨_, (dec X).tensor (dec Y)⟩

instance : Tensor (Gr C) where
  tObj := star
  tMap f g := arrow (U.map f ⊗ₐ U.map g) (Decomp.map_hom _ _ (p_nat f) (p_nat g))
  tMap_aid X Y := faithful (tMap_aid (U X) (U Y))
  tMap_seq f f' g g' := faithful (tMap_seq (U.map f) (U.map f') (U.map g) (U.map g'))
  add_tMap f f' g := faithful (add_tMap (U.map f) (U.map f') (U.map g))
  tMap_add f g g' := faithful (tMap_add (U.map f) (U.map g) (U.map g'))
  tAssoc X Y Z := iso (tAssoc (U X) (U Y) (U Z)) ((dec X).assoc_hom (dec Y) (dec Z))
  tBraid X Y := iso (tBraid (U X) (U Y)) ((dec X).braid_hom (dec Y))
  tUnit := inc 0 (tUnit C)
  tLUnit X := iso (tLUnit (U X)) (dec X).left_hom
  tRUnit X := iso (tRUnit (U X)) (dec X).right_hom
  tAssoc_nat f g h := faithful (tAssoc_nat (U.map f) (U.map g) (U.map h))
  tBraid_nat f g := faithful (tBraid_nat (U.map f) (U.map g))
  tPentagon W X Y Z := faithful (tPentagon (U W) (U X) (U Y) (U Z))
  tSymmetry X Y := faithful (tSymmetry (U X) (U Y))
  tHexagon X Y Z := faithful (tHexagon (U X) (U Y) (U Z))
  tLUnit_nat f := faithful (tLUnit_nat (U.map f))
  tRUnit_nat f := faithful (tRUnit_nat (U.map f))
  tTriangle X Y := faithful (tTriangle (U X) (U Y))

theorem single_unit : Single (tUnit (Gr C)) 0 := single_inc ..

theorem Single.tensor {X Y : Gr C} {i j : ℝ} (hx : Single X i) (hy : Single Y j) :
    Single (X ⊗ₒ Y) (i+j) := by
  have h := (dec X).conv_in (dec Y) i j (i+j)
  rw [hx.p, hy.p, tMap_aid, Mor.aid_seq, ite_eq_left rfl] at h
  exact single_iff.mpr h

@[instance_reducible] def mapT (F : TFun C D) : TFun (Gr C) (Gr D) where
  toAF := map F.toAF
  mul X Y := iso (F.mul (U X) (U Y)) ((dec X).mul_hom (dec Y) F)
  unit := iso F.unit (single_unit.allows (single_unit.map F.toAF) _)
  mul_nat f g := faithful (F.mul_nat (U.map f) (U.map g))
  assoc X Y Z := faithful (F.assoc (U X) (U Y) (U Z))
  braid X Y := faithful (F.braid (U X) (U Y))
  lunit X := faithful (F.lunit (U X))
  runit X := faithful (F.runit (U X))

@[instance_reducible] def incT : TFun C (Gr C) where
  toAF := inc 0
  mul X Y := iso (IsoA.refl (X ⊗ₒ Y)) ((show Single (inc 0 X ⊗ₒ inc 0 Y) 0 by
    simpa using (single_inc 0 X).tensor (single_inc 0 Y)).allows (single_inc ..) _)
  unit := IsoA.refl _
  mul_nat f g := faithful ((TFun.id C).mul_nat f g)
  assoc X Y Z := faithful ((TFun.id C).assoc X Y Z)
  braid X Y := faithful ((TFun.id C).braid X Y)
  lunit X := faithful ((TFun.id C).lunit X)
  runit X := faithful ((TFun.id C).runit X)
