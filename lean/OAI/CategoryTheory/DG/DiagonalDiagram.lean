import OAI.CategoryTheory.DG.OperationSquares
import OAI.CategoryTheory.DG.TotalKernel.Diagonal

/-!
The diagonal kernel of a diagram gives a representation over the product of that diagram and its
opposite.
-/

namespace OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W : Type} {loose : Bool}
  {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Map j A B}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}

open Functor.OplaxMonoidal

noncomputable def AlgebraDiagram.op (A : AlgebraDiagram V DG.DGCat) :
    AlgebraDiagram V DG.DGCat where
  obj x := DGCat.opp.obj (A.obj x)
  map f := DGCat.opp.map (A.map f)
  split p := DGCat.opp.map (A.split p) ≫ δ DGCat.opp _ _
  unit v := DGCat.opp.map (A.unit v) ≫ η DGCat.opp
  law := (A.post DGCat.opp).law

noncomputable def ModuleDiagram.op (X : ModuleDiagram A loose) : ModuleDiagram A.op loose where
  obj x := DGCat.opp.obj (X.obj x)
  map f := DGCat.opp.map (X.map f)
  split p := DGCat.opp.map (X.split p) ≫ δ DGCat.opp _ _
  law := (X.post DGCat.opp).law

noncomputable def AlgebraDiagram.Map.op (a : Map j A B) : Map j A.op B.op where
  app x := DGCat.opp.map (a.app x)
  maps := (a.post DGCat.opp).maps

noncomputable def ModuleDiagram.Map.op (u : Map a X Y) : Map a.op X.op Y.op where
  app x := DGCat.opp.map (u.app x)
  maps := (u.post DGCat.opp).maps

section

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

structure OplaxStructureMaps (F : C ⥤ D) [F.OplaxMonoidal] where
  splitMap {x l r} (f : x ⟶ l ⊗ r) : F.obj x ⟶ F.obj l ⊗ F.obj r
  unitMap {x} (f : x ⟶ 𝟙_ C) : F.obj x ⟶ 𝟙_ D
  splitMap_eq : @splitMap = fun {_ _ _} f => F.map f ≫ δ F _ _
  unitMap_eq : @unitMap = fun {_} f => F.map f ≫ η F

namespace OplaxStructureMaps

variable {A : AlgebraDiagram V C} {B : AlgebraDiagram W C}
  {a : AlgebraDiagram.Map j A B} {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}
  {F : C ⥤ D} [F.OplaxMonoidal]

noncomputable def standard (F : C ⥤ D) [F.OplaxMonoidal] : OplaxStructureMaps F where
  splitMap f := F.map f ≫ δ F _ _
  unitMap f := F.map f ≫ η F
  splitMap_eq := rfl
  unitMap_eq := rfl

theorem eq_standard (H : OplaxStructureMaps F) : H = standard F := by
  obtain ⟨_, _, rfl, rfl⟩ := H
  rfl

section

variable {E : Type*} [Category* E] [MonoidalCategory E]
  {G : D ⥤ E} [G.OplaxMonoidal]

noncomputable def thenFormula (H : OplaxStructureMaps F) (I : OplaxStructureMaps G) :
    OplaxStructureMaps (F ⋙ G) where
  splitMap f := I.splitMap (H.splitMap f)
  unitMap f := I.unitMap (H.unitMap f)
  splitMap_eq := by
    funext x l r f
    rw [H.splitMap_eq, I.splitMap_eq]
    dsimp only
    rw [G.map_comp, assoc]
    rfl
  unitMap_eq := by
    funext x f
    rw [H.unitMap_eq, I.unitMap_eq]
    dsimp only
    rw [G.map_comp, assoc]
    rfl

end

variable (H : OplaxStructureMaps F) [IsIso (η F)]

noncomputable def algebraDiagram (A : AlgebraDiagram V C) : AlgebraDiagram V D where
  obj x := F.obj (A.obj x)
  map f := F.map (A.map f)
  split p := H.splitMap (A.split p)
  unit v := H.unitMap (A.unit v)
  law := by rw [H.eq_standard]; exact (A.post F).law

noncomputable def algebraDiagramMap (a : AlgebraDiagram.Map j A B) :
    AlgebraDiagram.Map j (H.algebraDiagram A) (H.algebraDiagram B) where
  app x := F.map (a.app x)
  maps := by rw [H.eq_standard]; exact (a.post F).maps

noncomputable def moduleDiagram (X : ModuleDiagram A loose) :
    ModuleDiagram (H.algebraDiagram A) loose where
  obj x := F.obj (X.obj x)
  map f := F.map (X.map f)
  split p := H.splitMap (X.split p)
  law := by rw [H.eq_standard]; exact (X.post F).law

noncomputable def moduleDiagramMap (u : ModuleDiagram.Map a X Y) :
    ModuleDiagram.Map (H.algebraDiagramMap a) (H.moduleDiagram X) (H.moduleDiagram Y) where
  app x := F.map (u.app x)
  maps := by rw [H.eq_standard]; exact (u.post F).maps

end OplaxStructureMaps

end

/-! ## Diagonal with strict components -/

namespace TotalKernel

private noncomputable def resetHom {A : DG.DGCat} {M N : DGModule A} (f : M ⟶ N)
    (g : ∀ a, M.C a ⟶ N.C a)
    (h : ∀ a, g a = f.app a) : M ⟶ N where
  app := g
  linear := by intros; rw [h, h]; exact f.linear _ _

private noncomputable def composeOver {X Y Z : TotalKernel} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z where
  base := f.base ≫ g.base
  hom := resetHom (f ≫ g).hom
    (fun a => fiberHom f a.1 a.2 ≫ fiberHom g _ _)
    (fun a => (fiberHom_comp f g a.1 a.2).symm)

private theorem composeOver_eq {X Y Z : TotalKernel} (f : X ⟶ Y) (g : Y ⟶ Z) :
    composeOver f g = f ≫ g :=
  ext_fiberHom rfl fun a b => heq_of_eq (fiberHom_comp f g a b).symm

open _root_.OAI.CategoryTheory.DG.DGCat

noncomputable def diagSplit {A B D : DG.DGCat} (f : A ⟶ B ⊗ D) :
    diag.obj A ⟶ diag.obj B ⊗ diag.obj D where
  base := ⟨f, opp.map f ≫ δ opp _ _⟩
  hom := {
    app ab := Grassmann.viaHom f ab.2 ab.1
    linear := (composeOver (diag.map f) (δ diag B D)).hom.linear
  }

noncomputable def diagCounit {A : DG.DGCat} (f : A ⟶ 𝟙_ DG.DGCat) :
    diag.obj A ⟶ 𝟙_ TotalKernel where
  base := ⟨f, opp.map f ≫ η opp⟩
  hom := {
    app ab := Grassmann.viaHom f ab.2 ab.1
    linear := (composeOver (diag.map f) (η diag)).hom.linear
  }

noncomputable def diagFormula : OplaxStructureMaps diag where
  splitMap := diagSplit
  unitMap := diagCounit
  splitMap_eq := by funext _ l r f; exact composeOver_eq (diag.map f) (δ diag l r)
  unitMap_eq := by funext _ f; exact composeOver_eq (diag.map f) (η diag)

end TotalKernel

namespace TotalRepOver

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {Q : D ⥤ DG.DGCat} [Q.Monoidal]

noncomputable def flattenSplitHom {X Y Z : TotalRepOver Q} (f : X ⟶ Y ⊗ Z) :
    X.rep ⟶ DGModule.restrict (Q.map f.base ≫ δ Q _ _) (Y.rep.externalTensor Z.rep) := f.hom

noncomputable def flattenUnitHom {X : TotalRepOver Q} (f : X ⟶ 𝟙_ (TotalRepOver Q)) :
    X.rep ⟶ DGModule.restrict (Q.map f.base ≫ η Q) DGModule.scalar := f.hom

noncomputable def flattenSplit {X Y Z : TotalRepOver Q} (f : X ⟶ Y ⊗ Z) :
    (total Q).obj X ⟶ (total Q).obj Y ⊗ (total Q).obj Z :=
  TotalRep.tensorArrow (Q.map f.base ≫ δ Q _ _) (flattenSplitHom f)

noncomputable def flattenUnit {X : TotalRepOver Q} (f : X ⟶ 𝟙_ (TotalRepOver Q)) :
    (total Q).obj X ⟶ 𝟙_ TotalRep :=
  TotalRep.unitArrow (Q.map f.base ≫ η Q) (flattenUnitHom f)

noncomputable def totalFormula : OplaxStructureMaps (total Q) where
  splitMap := flattenSplit
  unitMap := flattenUnit
  splitMap_eq := rfl
  unitMap_eq := rfl

end TotalRepOver

/-! ## Diagonal representation operations -/

namespace TotalKernel
open DGModule _root_.OAI.CategoryTheory.DG.DGCat

variable {A B D : DG.DGCat}

noncomputable def diagHom (f : A ⟶ B) :
    diagonal A ⟶ restrict (f ⊗ₘ opp.map f) (diagonal B) where
  app ab := Grassmann.viaHom f ab.2 ab.1
  linear := (diag.map f).hom.linear

noncomputable def diagSplitHom (f : A ⟶ B ⊗ D) :
    diagonal A ⟶ restrict
      ((f ⊗ₘ (opp.map f ≫ δ opp _ _)) ≫ tensorδ _ _ _ _)
      ((diagonal B).externalTensor (diagonal D)) :=
  TotalRepOver.flattenSplitHom (diagSplit f)

noncomputable def diagUnitHom (f : A ⟶ 𝟙_ DG.DGCat) :
    diagonal A ⟶ restrict
      ((f ⊗ₘ (opp.map f ≫ η opp)) ≫ η (tensor DG.DGCat))
      scalar :=
  TotalRepOver.flattenUnitHom (diagCounit f)

end TotalKernel

/-! ## Diagonal representations -/

open TotalKernel

namespace TotalRep

private noncomputable abbrev diagonalTotal :=
  TotalKernel.diag ⋙ TotalRepOver.total (tensor DG.DGCat)

noncomputable def diagonal : DG.DGCat ⥤ TotalRep where
  obj A := ⟨_, TotalKernel.diagonal A⟩
  map f := ⟨f ⊗ₘ DGCat.opp.map f, TotalKernel.diagHom f⟩
  map_id := diagonalTotal.map_id
  map_comp := diagonalTotal.map_comp

noncomputable instance : TotalRep.diagonal.Monoidal := (inferInstance : diagonalTotal.Monoidal)

noncomputable def diagFormula : OplaxStructureMaps TotalRep.diagonal where
  splitMap f := tensorArrow _ (TotalKernel.diagSplitHom f)
  unitMap f := unitArrow _ (TotalKernel.diagUnitHom f)
  splitMap_eq := (TotalKernel.diagFormula.thenFormula TotalRepOver.totalFormula).splitMap_eq
  unitMap_eq := (TotalKernel.diagFormula.thenFormula TotalRepOver.totalFormula).unitMap_eq

end TotalRep

noncomputable def AlgebraDiagram.diagonal (A : AlgebraDiagram V DG.DGCat) :
    AlgebraRep (A.tensor A.op) where
  obj x := TotalKernel.diagonal (A.obj x)
  map f := diagHom (A.map f)
  split p := diagSplitHom (A.split p)
  unit v := diagUnitHom (A.unit v)
  law := (TotalRep.diagFormula.algebraDiagram A).law

noncomputable def AlgebraDiagram.Map.diagonal (a : Map j A B) :
    AlgebraRep.Map (a.tensor a.op) A.diagonal B.diagonal where
  app x := diagHom (a.app x)
  maps := (TotalRep.diagFormula.algebraDiagramMap a).maps

/-- Diagonal broad module of an action. -/
noncomputable def ModuleDiagram.diagonal (X : ModuleDiagram A loose) :
    ModuleRep A.diagonal (X.tensor X.op) where
  obj x := TotalKernel.diagonal (X.obj x)
  map f := diagHom (X.map f)
  split p := diagSplitHom (X.split p)
  law := (TotalRep.diagFormula.moduleDiagram X).law

noncomputable def ModuleDiagram.Map.diagonal (u : Map a X Y) :
    ModuleRep.Map a.diagonal (u.tensor u.op) X.diagonal Y.diagonal where
  app x := diagHom (u.app x)
  maps := (TotalRep.diagFormula.moduleDiagramMap u).maps

end OAI.CategoryTheory.DG
