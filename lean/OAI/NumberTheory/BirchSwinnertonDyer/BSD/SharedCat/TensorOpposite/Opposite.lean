module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Exactness, symmetry and monoidal functors on opposites
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorOpposite
open CategoryTheory Limits MonoidalCategory BraidedCategory Functor
  LaxMonoidal OplaxMonoidal Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

instance [SymmetricCategory C] : SymmetricCategory Cᵒᵖ where
  symmetry X Y := congrArg Quiver.Hom.op (SymmetricCategory.symmetry X.unop Y.unop)

instance [TensorExact C] : TensorExact Cᵒᵖ where
  leftColim X := preservesFiniteColimits_op (tensorLeft X.unop)
  rightColim X := preservesFiniteColimits_op (tensorRight X.unop)
  flat X := {
    leftLim := preservesFiniteLimits_op (tensorLeft X.unop)
    rightLim := preservesFiniteLimits_op (tensorRight X.unop) }

instance [BraidedCategory C] : (opOp C).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

instance [BraidedCategory C] : (unopUnop C).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

omit [MonoidalCategory D] in
theorem reassoc₃ {A B C' B' C'' Z : D}
    {f : A ⟶ B} {g : B ⟶ C'} {h : C' ⟶ Z}
    {i : A ⟶ B'} {j : B' ⟶ C''} {k : C'' ⟶ Z}
    (e : f ≫ g ≫ h = i ≫ j ≫ k) :
    (f ≫ g) ≫ h = (i ≫ j) ≫ k := by simpa

omit [MonoidalCategory D] in
theorem reassoc₁ {A B C' Z : D} {s : A ⟶ Z}
    {f : A ⟶ B} {g : B ⟶ C'} {h : C' ⟶ Z}
    (e : s = f ≫ g ≫ h) :
    s = (f ≫ g) ≫ h := by simpa

variable (F : C ⥤ D)

@[simps]
instance [F.OplaxMonoidal] : F.op.LaxMonoidal where
  ε := (η F).op
  μ X Y := (δ F X.unop Y.unop).op
  μ_natural_left f Z := congrArg Quiver.Hom.op (δ_natural_left F f.unop Z.unop)
  μ_natural_right Z f := congrArg Quiver.Hom.op (δ_natural_right F Z.unop f.unop)
  associativity X Y Z := congrArg Quiver.Hom.op (reassoc₃
    (OplaxMonoidal.associativity_inv F X.unop Y.unop Z.unop).symm)
  left_unitality X := congrArg Quiver.Hom.op (reassoc₁ (oplax_left_unitality F X.unop))
  right_unitality X := congrArg Quiver.Hom.op (reassoc₁ (oplax_right_unitality F X.unop))

@[simps]
instance [F.LaxMonoidal] : F.op.OplaxMonoidal where
  η := (ε F).op
  δ X Y := (μ F X.unop Y.unop).op
  δ_natural_left f Z := congrArg Quiver.Hom.op (μ_natural_left F f.unop Z.unop)
  δ_natural_right Z f := congrArg Quiver.Hom.op (μ_natural_right F Z.unop f.unop)
  oplax_associativity X Y Z := congrArg Quiver.Hom.op (reassoc₃
    (LaxMonoidal.associativity_inv F X.unop Y.unop Z.unop).symm)
  oplax_left_unitality X := congrArg Quiver.Hom.op (reassoc₁ (LaxMonoidal.left_unitality F X.unop))
  oplax_right_unitality X :=
    congrArg Quiver.Hom.op (reassoc₁ (LaxMonoidal.right_unitality F X.unop))

instance [F.Monoidal] : F.op.Monoidal where
  ε_η := congrArg Quiver.Hom.op (ε_η F)
  η_ε := congrArg Quiver.Hom.op (η_ε F)
  μ_δ X Y := congrArg Quiver.Hom.op (μ_δ F X.unop Y.unop)
  δ_μ X Y := congrArg Quiver.Hom.op (δ_μ F X.unop Y.unop)


theorem braid_δ [BraidedCategory C] [BraidedCategory D] [F.Braided] (X Y : C) :
    F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom := by
  rw [F.map_braiding, Category.assoc, Category.assoc, μ_δ, Category.comp_id]

instance [BraidedCategory C] [BraidedCategory D] [F.Braided] : F.op.Braided where
  braided X Y := congrArg Quiver.Hom.op (braid_δ F Y.unop X.unop)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorOpposite
