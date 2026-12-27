module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.PortExact

/-!
# A tower of localization diagrams

Each node of the diagram (global, Betti, finite places)
is given by an additive functor into towers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

open _root_.CategoryTheory CategoryTheory Limits Category
open P3.Paired

variable {C : Type*} [Category* C] [Abelian C]

open Strict

/-- Localization at each level, with paired complexes as input. -/
structure Lantern (D : Type*) (I : Type) (C : Type*)
    [Category* D] [Preadditive D] [Category* C] [Abelian C] where
  G : D ⥤ ℕᵒᵖ ⥤ C
  B : D ⥤ ℕᵒᵖ ⥤ C
  L : I → D ⥤ ℕᵒᵖ ⥤ C
  [addG : G.Additive]
  [addB : B.Additive]
  [addL : ∀ i, (L i).Additive]
  arch : G ⟶ B
  fin (i : I) : G ⟶ L i

attribute [instance] Lantern.addG Lantern.addB Lantern.addL

/-- A paired localization diagram. -/
structure Lines (I : Type) (C : Type*) [Category* C] [Preadditive C] where
  G : Pair C ℤ
  B : Pair C ℤ
  L : I → Pair C ℤ
  arch : G ⟶ B
  fin (i : I) : G ⟶ L i

variable {D : Type*} [Category* D] [Preadditive D] {I : Type}

abbrev Lines.plumb (A : Lines I C) : Plumb I C where
  G := (air C).obj A.G
  B := (air C).obj A.B
  L i := (air C).obj (A.L i)
  arch := (air C).map A.arch
  fin i := (air C).map (A.fin i)

namespace Lantern
variable (A : Lantern D I C)

abbrev pairG := Pair.mapFunctor ℤ A.G
abbrev pairB := Pair.mapFunctor ℤ A.B
abbrev pairL (i) := Pair.mapFunctor ℤ (A.L i)

abbrev pairArch : A.pairG ⟶ A.pairB := Pair.mapNatTrans ℤ A.arch
abbrev pairFin (i) : A.pairG ⟶ A.pairL i := Pair.mapNatTrans ℤ (A.fin i)

section
variable (F F' : Pair (ℕᵒᵖ ⥤ C) ℤ ⥤ CochainComplex C ℤ)

@[instance_reducible]
def project : Pair D ℤ ⥤ Plumb I C where
  obj X :=
    { G := F.obj (A.pairG.obj X)
      B := F.obj (A.pairB.obj X)
      L := fun i => F.obj ((A.pairL i).obj X)
      arch := F.map (A.pairArch.app X)
      fin := fun i => F.map ((A.pairFin i).app X) }
  map f :=
    { G := F.map (A.pairG.map f)
      B := F.map (A.pairB.map f)
      L := fun i => F.map ((A.pairL i).map f)
      arch := by dsimp only; rw [← F.map_comp, ← F.map_comp, NatTrans.naturality]
      fin := fun _ => by dsimp only; rw [← F.map_comp, ← F.map_comp, NatTrans.naturality] }
  map_id _ := by
    apply Plumb.hom_ext
    all_goals simp only [CategoryTheory.Functor.map_id, Plumb.id_G, Plumb.id_B, Plumb.id_L,
      implies_true]
  map_comp _ _ := by
    apply Plumb.hom_ext
    all_goals simp only [Functor.map_comp, Plumb.comp_G, Plumb.comp_B, Plumb.comp_L, implies_true]

variable {F F'}
def projectMap (τ : F ⟶ F') : A.project F ⟶ A.project F' where
  app X :=
    { G := τ.app (A.pairG.obj X)
      B := τ.app (A.pairB.obj X)
      L := fun i => τ.app ((A.pairL i).obj X)
      arch := (τ.naturality _).symm
      fin := fun _ => (τ.naturality _).symm }
  naturality _ _ _ := Plumb.hom_ext (τ.naturality _) (τ.naturality _) (fun _ => τ.naturality _)

end

/-- Finite faces. -/
@[instance_reducible]
def levels : ℕᵒᵖ ⥤ Pair D ℤ ⥤ Plumb I C where
  obj n := A.project ((Sweep.diagram C).flip.obj n)
  map f := A.projectMap ((Sweep.diagram C).flip.map f)
  map_id _ := by rw [CategoryTheory.Functor.map_id]; rfl
  map_comp _ _ := by rw [Functor.map_comp]; rfl

/-- Tower of localization diagrams. -/
abbrev view : Pair D ℤ ⥤ ℕᵒᵖ ⥤ Plumb I C := A.levels.flip

variable [HasLimitsOfShape ℕᵒᵖ C]

/-- Limit localization diagram. -/
abbrev scene := A.project (Sweep.final C)

abbrev lines (X : Pair D ℤ) : Lines I C where
  G := (Sweep.all C).obj (A.pairG.obj X)
  B := (Sweep.all C).obj (A.pairB.obj X)
  L i := (Sweep.all C).obj ((A.pairL i).obj X)
  arch := (Sweep.all C).map (A.pairArch.app X)
  fin i := (Sweep.all C).map ((A.pairFin i).app X)

lemma scene_obj (X) : A.scene.obj X = (A.lines X).plumb := rfl

def π (n : ℕᵒᵖ) : A.scene ⟶ A.levels.obj n :=
  A.projectMap
    (F' := (Sweep.diagram C).flip.obj n)
    { app := Sweep.π n
      naturality := fun _ _ => Sweep.naturality n }

@[instance_reducible]
def cone (X : Pair D ℤ) : Cone (A.view.obj X) where
  pt := A.scene.obj X
  π :=
    { app := fun n => (A.π n).app X
      naturality := by
        intro n m u
        erw [Functor.const_obj_map, id_comp]
        symm
        apply Plumb.hom_ext
        · exact Sweep.w (A.pairG.obj X) u
        · exact Sweep.w (A.pairB.obj X) u
        · exact fun i => Sweep.w ((A.pairL i).obj X) u }

@[reassoc]
lemma cone_naturality {X Y} (f : X ⟶ Y) (n : ℕᵒᵖ) :
    A.scene.map f ≫ (A.cone Y).π.app n = (A.cone X).π.app n ≫ (A.view.map f).app n :=
  (A.π n).naturality f

variable [Finite I]

@[no_expose]
def isLimit (X) (p : Plumb.Port I) :
    IsLimit ((Plumb.port C p).mapCone (A.cone X)) :=
  Plumb.isLimit_port (A.cone X)
    (Sweep.isLimit (A.pairG.obj X))
    (Sweep.isLimit (A.pairB.obj X))
    (fun i => Sweep.isLimit ((A.pairL i).obj X)) _

omit [HasLimitsOfShape ℕᵒᵖ C] in
lemma epi_view (X) {n m} (f : n ⟶ m)
    (hg : ∀ i, Epi ((A.G.obj (X.R i)).map f))
    (hb : ∀ i, Epi ((A.B.obj (X.R i)).map f))
    (hl : ∀ v i, Epi (((A.L v).obj (X.R i)).map f))
    (p : Plumb.Port I) :
    Epi ((Plumb.port C p).map ((A.view.obj X).map f)) :=
  Plumb.epi_port _
    (Sweep.epi_map (A.pairG.obj X) f hg)
    (Sweep.epi_map (A.pairB.obj X) f hb)
    (fun v => Sweep.epi_map ((A.pairL v).obj X) f (hl v)) _

end Lantern
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice
