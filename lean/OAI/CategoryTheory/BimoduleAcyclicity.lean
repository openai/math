import OAI.CategoryTheory.DG.ChainTests
import OAI.CategoryTheory.DG.KernelEquivalence

/-!
A differential bimodule vanishes in the homotopy category precisely when all of its component
cohomology groups vanish.
-/

namespace OAI.CategoryTheory

noncomputable section

namespace DG

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-!
## Exact pairs on derived matrices

Via the kernel equivalence.
-/

open Limits Category StableAbelian CofiberCalculus

namespace StableAbelian.ChainTests

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [Relative C] [Relative D] [HasCoproducts.{0} C] [HasCoproducts.{0} D] [StableAbelian D]
variable {I : Sort*} {ev : I → C ⥤ Cochain}

@[implicit_reducible]
def transfer (g : ChainTests ev) (e : C ≌ D) (d : Homotopical e.inverse) : StableAbelian C where
  saturated := fun _ _ _ => g.saturated
  three _ _ _ _ _ _ _ _ _ _ := g.three
  sums _ _ _ _ _ _ _ := g.sums
  suspension := e.functor ⋙ suspension ⋙ e.inverse
  contractibleMiddle := e.functor ⋙ contractibleMiddle ⋙ e.inverse
  incl := e.unitIso.hom ≫ Functor.whiskerLeft e.functor (Functor.whiskerRight incl e.inverse)
  proj := Functor.whiskerLeft e.functor (Functor.whiskerRight proj e.inverse)
  seq x := by
    apply ((seq (e.functor.obj x)).map e.inverse).iso
      (e.unitIso.app x).symm (Iso.refl _) (Iso.refl _)
    · simp
    · simp
  acyclic x := (preservesSES_of_preserves e.inverse).acyclic d (StableAbelian.acyclic _)

end StableAbelian.ChainTests
end DG

namespace BigradedDG.Morita.Bimodule
open _root_.CategoryTheory Limits DG DG.StableAbelian DG.CofiberCalculus

variable {I J : Type} (A : IndexedCategory I) (B : IndexedCategory J)

instance : Preadditive (Morita.Bimodule A B) :=
  .ofFullyFaithful (kernels A B).fullyFaithfulFunctor

instance : HasFiniteProducts (Morita.Bimodule A B) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (kernels A B).functor⟩

instance : Abelian (Morita.Bimodule A B) :=
  abelianOfEquivalence (kernels A B).functor

theorem exactCocontinuous_toKernel : ExactCocontinuous (toKernel A B) := by
  change ExactCocontinuous (kernels A B).functor
  exact ⟨toKernel_derives _ _, preservesSES_of_preserves _, sums_of_preserves _⟩

theorem exactCocontinuous_component (i : I) (j : J) :
    ExactCocontinuous (component (A := A) (B := B) i j) :=
  (exactCocontinuous_toKernel A B).comp (DGModule.exactCocontinuous_ev
      (A := MonoidalCategoryStruct.tensorObj A.toCategory (DGCat.opp.obj B.toCategory)) (i, j))

theorem grid : ChainTests (fun p : I × J => component (A := A) (B := B) p.1 p.2) where
  exactCocontinuous _ := exactCocontinuous_component _ _ _ _
  ext _ _ _ _ h := app_ext (fun i j x => by
    have k : BimoduleMap.app _ i j = BimoduleMap.app _ i j := h (i, j)
    rw [k])
  weakEq _ _ _ h i j := h (i, j)

instance : StableAbelian (Morita.Bimodule A B) :=
  (grid A B).transfer (kernels A B) (Kernel.toBimodules_homotopical _ _)

end BigradedDG.Morita.Bimodule

namespace DG
open _root_.CategoryTheory Limits StableAbelian CofiberCalculus

open scoped ZeroObject

theorem StableAbelian.ho_isZero_iff {C : Type*} [Category* C] [Abelian C] [Relative C]
    [HasCoproducts.{0} C] [StableAbelian C] (X : C) :
    IsZero (Ho.of X) ↔ Acyclic X := by
  have hz : IsZero (Ho.of (0 : C)) := (localizationFunctor C).map_isZero (isZero_zero C)
  rw [Acyclic, ← iso_iff]
  exact ⟨fun h => ⟨0, h.eq_of_src _ _, hz.eq_of_src _ _⟩, fun _ => hz.of_iso (asIso (ho 0))⟩

end DG

namespace BigradedDG.Morita.Bimodule
open _root_.CategoryTheory Limits DG DG.StableAbelian DG.CofiberCalculus
open OAI.Algebra.BigradedComplex BigradedDG DGCat MonoidalCategory
open scoped ZeroObject

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

theorem ho_isZero_iff (P : Morita.Bimodule A B) :
    IsZero (Ho.of P) ↔ ∀ i j, Subsingleton (P.cohomology i j) := by
  have hz (i j) : Chains.Acyclic ((component i j).obj (0 : Morita.Bimodule A B)) := by
    have := (exactCocontinuous_component A B i j).preservesSES.zero
    exact Chains.acyclic_of_zero ((component i j).map_isZero (isZero_zero _))
  rw [StableAbelian.ho_isZero_iff, Acyclic]
  refine ⟨fun w i j => ?_, fun a i j => ?_⟩
  · have := (component_derives i j) w
    exact Chains.acyclic_iff.mp ((Chains.weakEq_acyclic this).mpr (hz i j))
  · exact Chains.weakEq_of_acyclic ((component i j).map 0)
      (Chains.acyclic_iff.mpr (a i j)) (hz i j)

end BigradedDG.Morita.Bimodule

end

end OAI.CategoryTheory
