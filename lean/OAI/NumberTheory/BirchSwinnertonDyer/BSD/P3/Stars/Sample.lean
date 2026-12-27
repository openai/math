module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.FaceMap.FaceMapWith

/-!
# Samples: schemes on varying blocks, and their cochains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable {J K : Finset ι}

/-- A scheme on a varying block of vertices. -/
structure Sample (p : Aster ι G → Prop) where
  block : Finset ι
  test : Tests p block

def Tests.sample (M : Tests p J) : Sample p := ⟨J,M⟩

def Tests.relax (M : Tests p J) (h : p ≤ q) : Tests q J :=
  ⟨M.val, fun s => h _ (M.property s)⟩

lemma Tests.axes (M : Tests b.Valid J) : (↑J : Set ι) ⊆ b.axes := by
  rcases J.eq_empty_or_nonempty with rfl|h
  · simp
  · let s : FaceIx J := ⟨J, le_rfl, h⟩
    have a := (M.property s).1
    rw [M.val.face] at a
    exact a

namespace Sample

def stars (A : Sample p) : FaceIx A.block ⥤ Subtype p := A.test.stars

/-- Restriction: remove vertices and restrict retained faces. -/
structure Arrow (A B : Sample p) : Prop where
  sub : B.block ⊆ A.block
  le (s) : A.stars.obj (liftFace sub s) ≤ B.stars.obj s

instance : Preorder (Sample p) where
  le := Arrow
  le_refl _ := ⟨le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h k :=
    ⟨k.sub.trans h.sub, fun s => (h.le (liftFace k.sub s)).trans (k.le s)⟩

lemma arrow {A B : Sample p} (h : A ≤ B) : A.Arrow B := h

lemma ofArrow {A B : Sample p} (h : A.Arrow B) : A ≤ B := h

lemma sample_le (M N : Tests p J) :
    M.sample ≤ N.sample ↔ M ≤ N :=
  ⟨fun h => (arrow h).le, fun h => ofArrow ⟨le_rfl,h⟩⟩

def ofTests (p : Aster ι G → Prop) (J) : Tests p J ⥤ Sample p :=
  (show Monotone Tests.sample from fun _ _ h => (sample_le ..).2 h).functor

def relax (A : Sample p) (h : p ≤ q) : Sample q :=
  ⟨A.block,A.test.relax h⟩

def enlarge (h : p ≤ q) : Sample p ⥤ Sample q :=
  (show Monotone (fun A => A.relax h) from fun _ _ k =>
    ofArrow ⟨(arrow k).sub,(arrow k).le⟩).functor

lemma axes (A : Sample b.Valid) : (↑A.block : Set ι) ⊆ b.axes := A.test.axes

variable [LinearOrder ι] (d : ℤ) {A B : Sample p}

def Arrow.coeff (f : Arrow A B) (X : Subtype p ⥤ C) :
    (simplexFaceMap f.sub).functor ⋙ A.stars ⋙ X ⟶ B.stars ⋙ X :=
  Functor.whiskerRight
    (show (simplexFaceMap f.sub).functor ⋙ A.stars ⟶ B.stars from
      { app := fun s => homOfLE (f.le s) }) X

variable [Preadditive C] [HasFiniteBiproducts C]

/-- The cochain complex of a scheme. -/
def cochain (A : Sample p) : (Subtype p ⥤ C) ⥤ CochainComplex C ℤ :=
  (Functor.whiskeringLeft ..).obj A.stars ⋙
    ((simplex A.block).offset d).cochainFunctor

/-- Restriction map of complexes. -/
def Arrow.cochain (f : Arrow A B) :
    A.cochain (C:=C) d ⟶ B.cochain d where
  app X := ((simplexFaceMap f.sub).offset d).resWith (X:=A.stars ⋙ X) (f.coeff X)
  naturality X Y η :=
    ((simplexFaceMap f.sub).offset d).resWith_naturality (f.coeff X) (f.coeff Y)
      (Functor.whiskerLeft A.stars η) (Functor.whiskerLeft B.stars η)
      (fun s => (η.naturality (homOfLE (f.le s))).symm)

def cochains : Sample p ⥤ (Subtype p ⥤ C) ⥤ CochainComplex C ℤ where
  obj A := A.cochain d
  map f := (arrow f.le).cochain d
  map_id A := by
    ext X : 2
    let a := arrow (𝟙 A).le
    have e : a.coeff X = 𝟙 (A.stars ⋙ X) := by ext; exact X.map_id _
    change (Cell.FaceMap.id ((simplex A.block).offset d)).resWith
      (X:=A.stars ⋙ X) (a.coeff X) = _
    rw [e]
    exact (Cell.FaceMap.resWith_id ..).trans (Cell.FaceMap.res_id _)
  map_comp f g := by
    ext X : 2
    symm
    let a := arrow f.le
    let b := arrow g.le
    exact ((simplexFaceMap b.sub).offset d).comp_resWith ((simplexFaceMap a.sub).offset d)
      (Z:=_ ⋙ X) (X:=_ ⋙ X) (b.coeff X) (a.coeff X) ((arrow (f ≫ g).le).coeff X)
      (fun _ => (X.map_comp ..).symm)

variable (X : Subtype p ⥤ C)

def tower : Sample p ⥤ CochainComplex C ℤ :=
  (cochains d).flip.obj X

def towerMap {X Y : Subtype p ⥤ C} (η : X ⟶ Y) :
    tower d X ⟶ tower d Y :=
  (cochains d).flip.map η

lemma tower_map_ofTests {A B : Tests p J} (f : A ⟶ B) :
    (tower d X).map ((ofTests p J).map f) =
      ((simplex J).offset d).cochainMap ((Tests.diagram X J).map f) :=
  Cell.FaceMap.id_resWith (c:=(simplex J).offset d) ((Tests.diagram X J).map f)

lemma enlarge_tower (h : p ≤ q) (Y : Subtype q ⥤ C) :
    enlarge h ⋙ tower d Y = tower d ((restrict h).obj Y) := rfl

end Sample

namespace FaceLimit

variable [LinearOrder ι] [Preadditive C] [HasFiniteBiproducts C]
variable {X Y : Subtype p ⥤ C} (F : FaceLimit X) (d : ℤ)

def atSample (A : Sample p) : faceIncl A.block ⋙ F.diagram ⟶ A.stars ⋙ X where
  app s := F.proj _ (A.test.val.face s).ge
  naturality _ _ f := (F.map_proj f.le _ _).trans (F.proj_map (A.stars.map f) _).symm

/-- Evaluation at a scheme on the same block. -/
def eval (A : Sample p) :
    (faceCochain d A.block).obj F.diagram ⟶ (A.cochain d).obj X :=
  ((simplex A.block).offset d).cochainMap (F.atSample A)

/-- Evaluation starting on a larger block. -/
def evalFrom (A : Sample p) (h : A.block ⊆ J) :
    (faceCochain d J).obj F.diagram ⟶ (A.cochain d).obj X :=
  (faceRes d h).app F.diagram ≫ F.eval d A

@[simp]
lemma evalFrom_refl (A : Sample p) :
    F.evalFrom d A Finset.Subset.rfl = F.eval d A := by
  simp [evalFrom]

@[reassoc]
lemma eval_naturality (H : FaceLimit Y) (η : X ⟶ Y) (A : Sample p) :
    (faceCochain d A.block).map (F.map H η) ≫ H.eval d A =
      F.eval d A ≫ (A.cochain d).map η := by
  have e : Functor.whiskerLeft (faceIncl A.block) (F.map H η) ≫ H.atSample A =
      F.atSample A ≫ Functor.whiskerLeft A.stars η := by
    ext; exact F.map_app_proj ..
  let T := ((simplex A.block).offset d).cochainFunctor (C:=C)
  exact (T.map_comp _ _).symm.trans ((congrArg T.map e).trans (T.map_comp _ _))

@[reassoc]
lemma evalFrom_naturality (H : FaceLimit Y) (η : X ⟶ Y) (A : Sample p) (h : A.block ⊆ J) :
    (faceCochain d J).map (F.map H η) ≫ H.evalFrom d A h =
      F.evalFrom d A h ≫ (A.cochain d).map η := by
  unfold evalFrom
  rw [NatTrans.naturality_assoc,eval_naturality,Category.assoc]

@[reassoc]
lemma evalFrom_map {A B : Sample p} (h : A.block ⊆ J) (f : A ⟶ B) :
    F.evalFrom d A h ≫ (Sample.tower d X).map f =
      F.evalFrom d B ((Sample.arrow f.le).sub.trans h) := by
  let a := Sample.arrow f.le
  exact ((simplexFaceMap a.sub).offset d).comp_resWith ((simplexFaceMap h).offset d)
    (X:=A.stars ⋙ X) (Z:=faceIncl J ⋙ F.diagram)
    (a.coeff X) (F.atSample A) (F.atSample B)
    (fun i => F.proj_map (homOfLE (a.le i)) _)

end FaceLimit

namespace Sample

variable [LinearOrder ι] [Preadditive C] [HasFiniteBiproducts C]
variable (A : Sample p) (d : ℤ) (X : Subtype p ⥤ C)

/-- Projection, zero in other degrees. -/
def π (n : ℤ) (s : FaceIx A.block) :
    ((A.cochain d).obj X).X n ⟶ X.obj (A.stars.obj s) :=
  ((simplex A.block).offset d).π (A.stars ⋙ X) n s

lemma π_ext {T : C} {n} {f g : T ⟶ ((A.cochain d).obj X).X n}
    (h : ∀ s : FaceIx A.block, (s.val.card:ℤ) + d = n →
      f ≫ A.π d X n s = g ≫ A.π d X n s) : f = g :=
  ((simplex A.block).offset d).π_ext (A.stars ⋙ X) h

lemma π_zero (n) (s : FaceIx A.block) (h : (s.val.card:ℤ) + d ≠ n) :
    A.π d X n s = 0 :=
  ((simplex A.block).offset d).π_zero (A.stars ⋙ X) h

lemma d_π (n : ℤ) (s : FaceIx A.block) :
    ((A.cochain d).obj X).d n (n+1) ≫ A.π d X (n+1) s =
      (simplex A.block).δ (A.stars ⋙ X) (A.π d X n) s :=
  ((simplex A.block).offset d).d_π (A.stars ⋙ X) n s

@[reassoc]
lemma map_π {X Y : Subtype p ⥤ C} (η : X ⟶ Y) (n) (s) :
    ((A.cochain d).map η).f n ≫ A.π d Y n s =
      A.π d X n s ≫ η.app (A.stars.obj s) :=
  ((simplex A.block).offset d).cochainMap_π (Functor.whiskerLeft _ η) n s

variable {A}

@[reassoc]
lemma tower_map_π {B} (f : A ⟶ B) (n) (s) :
    ((tower d X).map f).f n ≫ B.π d X n s =
      A.π d X n (liftFace (arrow f.le).sub s) ≫ X.map (homOfLE ((arrow f.le).le s)) :=
  ((simplexFaceMap (arrow f.le).sub).offset d).resWith_π
    (X:=A.stars ⋙ X) ((arrow f.le).coeff X) n s

variable (A) {X}

@[reassoc]
lemma eval_π (F : FaceLimit X) (n) (s) :
    (F.eval d A).f n ≫ A.π d X n s =
      faceCochain.π d A.block F.diagram n s ≫ F.proj (A.stars.obj s) (A.test.val.face s).ge :=
  ((simplex A.block).offset d).cochainMap_π (F.atSample A) n s

end Sample
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
