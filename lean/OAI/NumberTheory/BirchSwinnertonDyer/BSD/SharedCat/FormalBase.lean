module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalSingle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Realization by an additive functor

`Formal.actBase`, `Formal.cochainBase`: compatibility with any additive
functor (e.g., evaluation at a chart). Also compatible with restriction.

Preservation of limits and colimits of any shapes available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex Functor
open ComplexShape (up)

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {I : Type*} [Preorder I] [Finite I] (F : Formal I T)
  {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
  (G : C ⥤ D) [G.Additive]

namespace Formal

def cochainBase (X : T ⥤ C) :
    F.cochain.obj X ⋙ G.mapHomologicalComplex _ ≅ F.cochain.obj (X ⋙ G) :=
  NatIso.ofComponents (fun t => F.cell.cochainIso G ((F.corners.obj X).obj t))
    (fun f => F.cell.cochainComparison_naturality G ((F.corners.obj X).map f))

def actBase (X : ChDiagram T C) :
    F.act.obj X ⋙ G.mapHomologicalComplex _ ≅ F.act.obj (X ⋙ G.mapHomologicalComplex (up ℤ)) :=
  NatIso.ofComponents (fun t => F.cell.totalIso G ((F.corners.obj X).obj t))
    (fun f => F.cell.totalComparison_naturality G ((F.corners.obj X).map f))

@[reassoc]
lemma cochainBase_πObj (X : T ⥤ C) (t n i) :
    ((F.cochainBase G X).hom.app t).f n ≫ F.πObj _ t n i =
      G.map (F.πObj X t n i) :=
  F.cell.cochainIso_hom_π G ((F.corners.obj X).obj t) n i

@[reassoc]
lemma cochainBase_naturality {X Y : T ⥤ C} (a : X ⟶ Y) :
    whiskerRight (F.cochain.map a) _ ≫ (F.cochainBase G Y).hom =
      (F.cochainBase G X).hom ≫ F.cochain.map (whiskerRight a G) := by
  ext t : 2
  exact F.cell.cochainComparison_naturality G ((F.corners.map a).app t)

def cochainBaseNat :
    F.cochain ⋙ (whiskeringRight T _ _).obj (G.mapHomologicalComplex _) ≅
      (whiskeringRight T _ _).obj G ⋙ F.cochain :=
  NatIso.ofComponents (fun X => F.cochainBase G X) (fun a => F.cochainBase_naturality G a)

@[reassoc]
lemma cochainBase_natTrans {H : C ⥤ D} [H.Additive] (τ : G ⟶ H) (X : T ⥤ C) :
    whiskerLeft _ (τ.mapHomologicalComplex _) ≫ (F.cochainBase H X).hom =
      (F.cochainBase G X).hom ≫ F.cochain.map (whiskerLeft X τ) := by
  ext t : 2
  exact F.cell.cochainComparison_natTrans G _ τ

@[reassoc]
lemma actBase_π (X : ChDiagram T C) (t n q i) :
    ((F.actBase G X).hom.app t).f n ≫ F.π _ t n q i =
      G.map (F.π X t n q i) :=
  F.cell.totalIso_hom_totalπ G ((F.corners.obj X).obj t) n q i

@[reassoc]
lemma actBase_naturality {X Y : ChDiagram T C} (a : X ⟶ Y) :
    whiskerRight (F.act.map a) _ ≫ (F.actBase G Y).hom =
      (F.actBase G X).hom ≫ F.act.map (whiskerRight a (G.mapHomologicalComplex _)) := by
  ext t : 2
  exact F.cell.totalComparison_naturality G ((F.corners.map a).app t)

def actBaseNat :
    F.act ⋙ (whiskeringRight T _ _).obj (G.mapHomologicalComplex _) ≅
      (whiskeringRight T _ _).obj (G.mapHomologicalComplex _) ⋙ F.act :=
  NatIso.ofComponents (fun X => F.actBase G X) (fun a => F.actBase_naturality G a)

@[reassoc]
lemma actBase_natTrans {H : C ⥤ D} [H.Additive] (τ : G ⟶ H) (X : ChDiagram T C) :
    whiskerLeft _ (τ.mapHomologicalComplex _) ≫ (F.actBase H X).hom =
      (F.actBase G X).hom ≫ F.act.map (whiskerLeft X (τ.mapHomologicalComplex _)) := by
  ext t : 2
  exact F.cell.totalComparison_natTrans G _ τ

namespace Point
variable {F} (p : F.Point)

@[reassoc]
lemma incl_base (X : ChDiagram T C) :
    whiskerRight (p.incl X) _ ≫ (F.actBase G X).hom =
      p.incl (X ⋙ G.mapHomologicalComplex _) := by
  ext t n
  apply π_ext; rintro _ i rfl
  rw [NatTrans.comp_app, comp_f, Category.assoc, actBase_π]
  obtain rfl | h := eq_or_ne i p.base
  · rw [p.deg, sub_zero, incl_π]
    exact (G.map_comp _ _).symm.trans (congrArg G.map (p.incl_π X t n))
  · rw [incl_π_ne _ _ _ _ _ h]
    exact (G.map_comp _ _).symm.trans ((congrArg G.map (p.incl_π_ne X t n _ h)).trans (G.map_zero ..))

@[reassoc]
lemma incl₀_base (X : T ⥤ C) (t) :
    G.map (p.incl₀ X t) ≫ ((F.cochainBase G X).hom.app t).f 0 =
      p.incl₀ (X ⋙ G) t := by
  apply πObj_ext; intro i _
  erw [Category.assoc, cochainBase_πObj]
  obtain rfl | h := eq_or_ne i p.base
  · erw [← G.map_comp, incl₀_πObj, incl₀_πObj]; rfl
  · erw [← G.map_comp, incl₀_πObj_ne _ _ _ h, incl₀_πObj_ne _ _ _ h, G.map_zero]

end Point

end Formal

namespace Slot
variable (ps : List (Cut T))

def baseObj (X : T ⥤ C) :
    (slotObj ps).obj X ⋙ G.mapHomologicalComplex _ ≅ (slotObj ps).obj (X ⋙ G) :=
  (slotFormal ps).cochainBase G X

@[reassoc]
lemma baseObj_naturality {X Y : T ⥤ C} (a : X ⟶ Y) :
    whiskerRight ((slotObj ps).map a) _ ≫ (baseObj G ps Y).hom =
      (baseObj G ps X).hom ≫ (slotObj ps).map (whiskerRight a G) :=
  (slotFormal ps).cochainBase_naturality G a

@[reassoc]
lemma baseObj_natTrans {H : C ⥤ D} [H.Additive] (τ : G ⟶ H) (X : T ⥤ C) :
    whiskerLeft _ (τ.mapHomologicalComplex _) ≫ (baseObj H ps X).hom =
      (baseObj G ps X).hom ≫ (slotObj ps).map (whiskerLeft X τ) :=
  (slotFormal ps).cochainBase_natTrans G τ X


def base (X : ChDiagram T C) :
    (slot ps).obj X ⋙ G.mapHomologicalComplex _ ≅ (slot ps).obj (X ⋙ G.mapHomologicalComplex (up ℤ)) :=
  (slotFormal ps).actBase G X

@[reassoc]
lemma base_naturality {X Y : ChDiagram T C} (a : X ⟶ Y) :
    whiskerRight ((slot ps).map a) _ ≫ (base G ps Y).hom =
      (base G ps X).hom ≫ (slot ps).map (whiskerRight a (G.mapHomologicalComplex _)) :=
  (slotFormal ps).actBase_naturality G a

@[reassoc]
lemma base_natTrans {H : C ⥤ D} [H.Additive] (τ : G ⟶ H) (X : ChDiagram T C) :
    whiskerLeft _ (τ.mapHomologicalComplex _) ≫ (base H ps X).hom =
      (base G ps X).hom ≫ (slot ps).map (whiskerLeft X (τ.mapHomologicalComplex _)) :=
  (slotFormal ps).actBase_natTrans G τ X

@[reassoc]
lemma res_base (X : ChDiagram T C) :
    whiskerRight (res ps X) _ ≫ (base G ps X).hom =
      res ps (X ⋙ G.mapHomologicalComplex _) :=
  (point ps).incl_base G X

@[reassoc]
lemma res₀_baseObj (X : T ⥤ C) (t) :
    G.map (res₀ ps X t) ≫ ((baseObj G ps X).hom.app t).f 0 =
      res₀ ps (X ⋙ G) t :=
  (point ps).incl₀_base G X t

end Slot

section
variable (K : Type*) [Category* K]

namespace Formal
section
variable {E : Type*} [Category* E]
omit [Finite I]

instance [Preadditive E] : (F.corners (C := E)).Additive where
  map_add := by intros; rfl

instance [HasLimitsOfShape K E] : PreservesLimitsOfShape K (F.corners (C := E)) := by
  refine preservesLimitsOfShape_of_evaluation _ _ fun t =>
    preservesLimitsOfShape_of_evaluation _ _ fun i => ?_
  change PreservesLimitsOfShape K ((evaluation T E).obj (t + F.weight i))
  infer_instance

instance [HasColimitsOfShape K E] : PreservesColimitsOfShape K (F.corners (C := E)) := by
  refine preservesColimitsOfShape_of_evaluation _ _ fun t =>
    preservesColimitsOfShape_of_evaluation _ _ fun i => ?_
  change PreservesColimitsOfShape K ((evaluation T E).obj (t + F.weight i))
  infer_instance
end

instance : (F.cochain (C := C)).Additive := by
  unfold cochain; infer_instance

instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (F.cochain (C := C)) := by
  unfold cochain; infer_instance

instance [HasFiniteLimits C] :
    PreservesFiniteLimits (F.cochain (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (F.cochain (C := C)) := by
  unfold cochain; infer_instance

instance [HasFiniteColimits C] :
    PreservesFiniteColimits (F.cochain (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance : (F.act (C := C)).Additive := by
  unfold act; infer_instance

instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (F.act (C := C)) := by
  unfold act; infer_instance

instance [HasFiniteLimits C] :
    PreservesFiniteLimits (F.act (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (F.act (C := C)) := by
  unfold act; infer_instance

instance [HasFiniteColimits C] :
    PreservesFiniteColimits (F.act (C := C)) :=
  ⟨fun _ => by infer_instance⟩

end Formal

section
variable (ps : List (Cut T))

instance : (slotObj ps (C := C)).Additive := by
  unfold slotObj; infer_instance

instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (slotObj ps (C := C)) := by
  unfold slotObj; infer_instance

instance [HasFiniteLimits C] :
    PreservesFiniteLimits (slotObj ps (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (slotObj ps (C := C)) := by
  unfold slotObj; infer_instance

instance [HasFiniteColimits C] :
    PreservesFiniteColimits (slotObj ps (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance : (slot ps (C := C)).Additive := by
  unfold slot; infer_instance

instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (slot ps (C := C)) := by
  unfold slot; infer_instance

instance [HasFiniteLimits C] :
    PreservesFiniteLimits (slot ps (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (slot ps (C := C)) := by
  unfold slot; infer_instance

instance [HasFiniteColimits C] :
    PreservesFiniteColimits (slot ps (C := C)) :=
  ⟨fun _ => by infer_instance⟩

end
section
variable {I : Type*} [LinearOrder I] [Fintype I] (P : I → Bool → Cut T)

instance : (finiteCechObj P (C := C)).Additive := by
  unfold finiteCechObj; infer_instance

instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (finiteCechObj P (C := C)) := by
  unfold finiteCechObj; infer_instance

instance [HasFiniteLimits C] :
    PreservesFiniteLimits (finiteCechObj P (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (finiteCechObj P (C := C)) := by
  unfold finiteCechObj; infer_instance

instance [HasFiniteColimits C] :
    PreservesFiniteColimits (finiteCechObj P (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance : (finiteCech P (C := C)).Additive := by
  unfold finiteCech; infer_instance

instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (finiteCech P (C := C)) := by
  unfold finiteCech; infer_instance

instance [HasFiniteLimits C] :
    PreservesFiniteLimits (finiteCech P (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (finiteCech P (C := C)) := by
  unfold finiteCech; infer_instance

instance [HasFiniteColimits C] :
    PreservesFiniteColimits (finiteCech P (C := C)) :=
  ⟨fun _ => by infer_instance⟩

end

variable (J : Type*) [Category* J] (I : Type*) [LinearOrder I] [Finite I]

instance : (globalComplex J I (C := C)).Additive := by
  unfold globalComplex; infer_instance

instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (globalComplex J I (C := C)) := by
  unfold globalComplex; infer_instance

instance [HasFiniteLimits C] :
    PreservesFiniteLimits (globalComplex J I (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (globalComplex J I (C := C)) := by
  unfold globalComplex; infer_instance

instance [HasFiniteColimits C] :
    PreservesFiniteColimits (globalComplex J I (C := C)) :=
  ⟨fun _ => by infer_instance⟩

omit [HasFiniteBiproducts C] in
local instance :
    (complexOfFunctorsToFunctorToComplex : CochainComplex (J ⥤ C) ℤ ⥤ _).Additive where
  map_add := by intros; rfl

local instance [HasLimitsOfShape K C] : PreservesLimitsOfShape K
    (complexOfFunctorsToFunctorToComplex : CochainComplex (J ⥤ C) ℤ ⥤ _) := by
  refine preservesLimitsOfShape_of_evaluation _ _ fun j =>
    preservesLimitsOfShape_of_eval _ fun n => ?_
  change PreservesLimitsOfShape K (eval _ (up ℤ) n ⋙ (evaluation J C).obj j)
  infer_instance

local instance [HasColimitsOfShape K C] : PreservesColimitsOfShape K
    (complexOfFunctorsToFunctorToComplex : CochainComplex (J ⥤ C) ℤ ⥤ _) := by
  refine preservesColimitsOfShape_of_evaluation _ _ fun j =>
    preservesColimitsOfShape_of_eval _ fun n => ?_
  change PreservesColimitsOfShape K (eval _ (up ℤ) n ⋙ (evaluation J C).obj j)
  infer_instance

instance : (globalTotal J I (C := C)).Additive := by
  unfold globalTotal; infer_instance

instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (globalTotal J I (C := C)) := by
  unfold globalTotal; infer_instance

instance [HasFiniteLimits C] :
    PreservesFiniteLimits (globalTotal J I (C := C)) :=
  ⟨fun _ => by infer_instance⟩

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (globalTotal J I (C := C)) := by
  unfold globalTotal; infer_instance

instance [HasFiniteColimits C] :
    PreservesFiniteColimits (globalTotal J I (C := C)) :=
  ⟨fun _ => by infer_instance⟩

end
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
