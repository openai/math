module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAddMatch

/-!
# A commuting cube of biadditive comparisons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
open CategoryTheory Category

namespace Tracks

variable {A B D E : Type*} [Category* A] [Category* B] [Category* D] [Category* E]
  {F : A ⥤ B} {G : D ⥤ E} {i : A ⥤ D} {j : B ⥤ E}
  {x y : A} {x' y' : B}

def over (e : F ⋙ j ≅ i ⋙ G) (u : x' ≅ F.obj x) :
    j.obj x' ≅ G.obj (i.obj x) :=
  j.mapIso u ≪≫ e.app x

set_option backward.isDefEq.respectTransparency false in
lemma along (e : F ⋙ j ≅ i ⋙ G)
    {u : x' ≅ F.obj x} {v : y' ≅ F.obj y} {f : x ⟶ y} {f' : x' ⟶ y'}
    (h : Tracks u v f f') :
    Tracks (over e u) (over e v) (i.map f) (j.map f') := by
  simp only [Tracks, over, Iso.trans_hom, Functor.mapIso_hom]
  erw [← j.map_comp_assoc, h.square, j.map_comp_assoc, ← Functor.comp_map,
    e.hom.naturality, assoc]
  rfl

end Tracks

namespace BiAdd.Compare

variable {P Q R : Type*} [Category* P] [Preadditive P]
  [Category* Q] [Preadditive Q]
  [Category* R] [Preadditive R]
variable {P' Q' R' : Type*} [Category* P'] [Preadditive P']
  [Category* Q'] [Preadditive Q']
  [Category* R'] [Preadditive R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'}
variable {sq : μ.Compare ν i j k}

variable {P₂ Q₂ R₂ : Type*} [Category* P₂] [Preadditive P₂]
  [Category* Q₂] [Preadditive Q₂]
  [Category* R₂] [Preadditive R₂]
variable {P₂' Q₂' R₂' : Type*} [Category* P₂'] [Preadditive P₂']
  [Category* Q₂'] [Preadditive Q₂']
  [Category* R₂'] [Preadditive R₂']

variable {μ₂ : BiAdd P₂ Q₂ R₂} {ν₂ : BiAdd P₂' Q₂' R₂'}
variable {i₂ : P₂ ⥤ P₂'} {j₂ : Q₂ ⥤ Q₂'} {k₂ : R₂ ⥤ R₂'}
variable {sq₂ : μ₂.Compare ν₂ i₂ j₂ k₂}

variable {F : P ⥤ P₂}
variable {G : Q ⥤ Q₂}
variable {H : R ⥤ R₂}
variable {F' : P' ⥤ P₂'}
variable {G' : Q' ⥤ Q₂'}
variable {H' : R' ⥤ R₂'}
variable {a : μ.Compare μ₂ F G H}
variable {b : ν.Compare ν₂ F' G' H'}
variable {ei : F ⋙ i₂ ≅ i ⋙ F'}
variable {ej : G ⋙ j₂ ≅ j ⋙ G'}
variable {ek : H ⋙ k₂ ≅ k ⋙ H'}

/-- Commutativity of a cube of comparison isos, at one pair of objects. -/
def FlatAt
    (sq : μ.Compare ν i j k) (sq₂ : μ₂.Compare ν₂ i₂ j₂ k₂)
    (a : μ.Compare μ₂ F G H)
    (b : ν.Compare ν₂ F' G' H')
    (ei : F ⋙ i₂ ≅ i ⋙ F')
    (ej : G ⋙ j₂ ≅ j ⋙ G')
    (ek : H ⋙ k₂ ≅ k ⋙ H')
    (x : P) (y : Q) : Prop :=
  (sq₂.app _ _).hom ≫ k₂.map (a.app x y).hom ≫ ek.hom.app _ =
    ν₂.map (ei.hom.app x) (ej.hom.app y) ≫
      (b.app _ _).hom ≫ H'.map (sq.app x y).hom

/-- Commutativity of a cube of comparison isos. -/
def Flat
    (sq : μ.Compare ν i j k) (sq₂ : μ₂.Compare ν₂ i₂ j₂ k₂)
    (a : μ.Compare μ₂ F G H)
    (b : ν.Compare ν₂ F' G' H')
    (ei : F ⋙ i₂ ≅ i ⋙ F')
    (ej : G ⋙ j₂ ≅ j ⋙ G')
    (ek : H ⋙ k₂ ≅ k ⋙ H') : Prop :=
  ∀ x y, sq.FlatAt sq₂ a b ei ej ek x y

open Tracks

set_option backward.isDefEq.respectTransparency false in
lemma FlatAt.tracks {x : P} {y : Q} {x₂ : P₂} {y₂ : Q₂}
    (h : sq.FlatAt sq₂ a b ei ej ek x y)
    (u : x₂ ≅ F.obj x) (v : y₂ ≅ G.obj y) :
    Tracks (b.pair (over ei u) (over ej v)) (over ek (a.pair u v))
      (sq.app x y).hom (sq₂.app x₂ y₂).hom := by
  simp only [Tracks, over, pair, Iso.trans_hom, Functor.mapIso_hom, iso_hom]
  erw [k₂.map_comp_assoc, ← sq₂.naturality_assoc, h, ν₂.comp_map_assoc, assoc]
  rfl

end BiAdd.Compare
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
