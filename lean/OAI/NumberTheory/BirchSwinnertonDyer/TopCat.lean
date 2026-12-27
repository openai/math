module
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Group

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v u

namespace BSD


/-- Preadditive category with Hausdorff topological Hom and separately
continuous composition. -/
class IsTopCat (C : Type u) [Category.{v} C] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] : Prop where
  isAdd (X Y : C) : IsTopologicalAddGroup (X ⟶ Y)
  t2 (X Y : C) : T2Space (X ⟶ Y)
  continuous_pre {X Y Z : C} (f : X ⟶ Y) : Continuous (fun g : Y ⟶ Z => f ≫ g)
  continuous_post {X Y Z : C} (g : Y ⟶ Z) : Continuous (fun f : X ⟶ Y => f ≫ g)

attribute [instance 50] IsTopCat.isAdd IsTopCat.t2

variable {C : Type u} [Category.{v} C] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [IsTopCat C]
    {X Y Z : C}

variable {I : Type*} {L : SummationFilter I}

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.HasSum.pre (f : X ⟶ Y) {g : I → (Y ⟶ Z)} {s}
    (h : HasSum g s L) : HasSum (fun i => f ≫ g i) (f ≫ s) L :=
  h.map (Preadditive.leftComp _ f) (IsTopCat.continuous_pre f)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.HasSum.post {f : I → (X ⟶ Y)} {s}
    (h : HasSum f s L) (g : Y ⟶ Z) : HasSum (fun i => f i ≫ g) (s ≫ g) L :=
  h.map (Preadditive.rightComp _ g) (IsTopCat.continuous_post g)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Summable.pre (f : X ⟶ Y) {g : I → (Y ⟶ Z)}
    (h : Summable g L) : Summable (fun i => f ≫ g i) L :=
  (h.hasSum.pre f).summable

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Summable.post {f : I → (X ⟶ Y)}
    (h : Summable f L) (g : Y ⟶ Z) : Summable (fun i => f i ≫ g) L :=
  (h.hasSum.post g).summable

theorem comp_tsum (f : X ⟶ Y) {g : I → (Y ⟶ Z)}
    (h : Summable g) : f ≫ (∑' i, g i) = ∑' i, f ≫ g i :=
  (h.hasSum.pre f).tsum_eq.symm

theorem tsum_comp {f : I → (X ⟶ Y)}
    (h : Summable f) (g : Y ⟶ Z) : (∑' i, f i) ≫ g = ∑' i, f i ≫ g :=
  (h.hasSum.post g).tsum_eq.symm

instance (priority := 50) topCat_continuousConstSMul
    {R : Type*} [Semiring R] [Linear R C] :
    ContinuousConstSMul R (X ⟶ Y) where
  continuous_const_smul r := by
    simpa only [Linear.smul_comp, Category.id_comp] using
      IsTopCat.continuous_pre (Z := Y) (r • 𝟙 X)

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
