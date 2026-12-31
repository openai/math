module

public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Point
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback

import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Projective line and coordinate faces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open QC

variable {k : Type} [CommRing k]

/-- Relative projective line. -/
abbrev ProjLine (X : Space k) := ProjSpace X (Fin 2)

namespace ProjLine

variable (X : Space k)

/-- Projection. -/
abbrev π : ProjLine X ⟶ X := ProjSpace.π X _

/-- Hyperplane line bundle. -/
abbrev O1 : Line (ProjLine X) := ProjSpace.O1 X _

/-- Coordinate section. -/
abbrev coord (i : Fin 2) : (O1 X).sheaf.Sec := ProjSpace.coord X i

/-- Coordinates on the ith face. -/
def faceCoord (i j : Fin 2) : (QC.unit X).Sec where
  eval {A} _ := if i = j then (0 : A) else (1 : A)
  naturality {A B} _ _ φ _ := by
    change φ (if _ then (0 : A) else (1 : A)) = if i = j then (0 : B) else (1 : B)
    split
    · exact φ.hom.map_zero
    · exact φ.hom.map_one

lemma faceCoord_span (i : Fin 2) ⦃A⦄ (x : X A) :
    Submodule.span A (Set.range fun j => (faceCoord X i j).eval x) = ⊤ := by
  change (Submodule.span A _ : Submodule A A) = ⊤
  obtain ⟨j,h⟩ := exists_ne i
  exact (Ideal.eq_top_iff_one _).mpr (Submodule.subset_span ⟨j, ite_eq_right (Ne.symm h)⟩)

/-- The section where coordinate i is zero. -/
def face (i : Fin 2) : X ⟶ ProjLine X :=
  ProjSpace.lift (𝟙 X) (Line.one X) (faceCoord X i) (faceCoord_span X i)

lemma face_π (i : Fin 2) : face X i ≫ π X = 𝟙 X := rfl

/-- Hyperplane line restricted to the face. -/
def faceIso (i : Fin 2) : ((QC.pull (face X i)).obj (O1 X).sheaf) ≅ QC.unit X :=
  ProjSpace.liftIso (𝟙 X) (Line.one X) (faceCoord X i) (faceCoord_span X i)

lemma map_faceIso (i j : Fin 2) :
    ((coord X j).pull (face X i)).map (faceIso X i).hom = faceCoord X i j :=
  ProjSpace.liftIso_hom_coord (𝟙 X) (Line.one X) (faceCoord X i) (faceCoord_span X i) _

variable {X} {A : CommAlgCat.{0} k}

set_option backward.isDefEq.respectTransparency.types false in
lemma coord_face (i : Fin 2) (x : X A) :
    (coord X i).eval ((face X i).app x) = 0 := by
  have h := congrArg (fun s => Sec.eval s x) (map_faceIso X i i)
  have z : (faceIso X i).hom.app x ((coord X i).eval ((face X i).app x)) = 0 :=
    h.trans (ite_eq_left rfl)
  simpa using! congrArg ((faceIso X i).inv.app x) z

lemma exists_frame {x : ProjLine X A} {i j : Fin 2} (ne : j ≠ i)
    (h : (coord X i).eval x = 0) :
    ∃ u : (O1 X).Frame x, u.coeff ((coord X j).eval x) = 1 := by
  let f := LinearMap.toSpanSingleton A _ ((coord X j).eval x)
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ProjSpace.span_coord x,
      Submodule.span_le]
    rintro _ ⟨l,rfl⟩
    change (coord X l).eval x ∈ f.range
    rcases (show l = i ∨ l = j by omega) with rfl|rfl
    · rw [h]
      exact f.range.zero_mem
    · exact ⟨1, one_smul _ _⟩
  let e := LinearEquiv.ofBijective f ⟨(HasRank.self A).injective_of_surjective
    ((O1 X).isLine x) hs, hs⟩
  exact ⟨⟨e.symm⟩, e.injective ((e.apply_symm_apply _).trans (one_smul A ((coord X j).eval x)).symm)⟩

lemma eq_face {x : ProjLine X A} {i : Fin 2} (h : (coord X i).eval x = 0) :
    x = (face X i).app ((π X).app x) := by
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨u,hu⟩ := exists_frame ne h
  obtain ⟨v,hv⟩ := exists_frame ne (coord_face i ((π X).app x))
  refine ProjSpace.point_ext_frame rfl u v (fun l => ?_)
  rcases (show l = i ∨ l = j by omega) with rfl|rfl
  · rw [h, coord_face, u.coeff_zero, v.coeff_zero]
  · rw [hu,hv]

variable (X)

/-- Iso of face and coordinate zero locus. -/
def faceZeros (i : Fin 2) : X ≅ (coord X i).zeros.space where
  hom := (coord X i).zeros.lift (face X i) (fun _ => coord_face i _)
  inv := (coord X i).zeros.ι ≫ π X
  hom_inv_id := rfl
  inv_hom_id := Space.hom_ext fun _ x => Subtype.ext (eq_face x.2).symm

lemma faceZeros_hom (i : Fin 2) :
    (faceZeros X i).hom ≫ (coord X i).zeros.ι = face X i := rfl

lemma faceZeros_inv (i : Fin 2) :
    (faceZeros X i).inv ≫ face X i = (coord X i).zeros.ι := by
  rw [← faceZeros_hom, Iso.inv_hom_id_assoc]

instance (i : Fin 2) : Mono (face X i) :=
  mono_of_mono_fac (face_π X i)

variable {X} {Y Z : Space k}

/-- Base change map. -/
def map (f : X ⟶ Y) : ProjLine X ⟶ ProjLine Y :=
  Grass.pullback f (QC.free Y (Fin 2)) 1

lemma pb (f : X ⟶ Y) : IsPullback (map f) (π X) (π Y) f :=
  Grass.isPullback f (QC.free Y (Fin 2)) 1

lemma map_id (X : Space k) : map (𝟙 X) = 𝟙 _ := rfl

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = map f ≫ map g := rfl

lemma face_square (f : X ⟶ Y) (i : Fin 2) :
    face X i ≫ map f = f ≫ face Y i := rfl

lemma face_pb (f : X ⟶ Y) (i : Fin 2) : IsPullback f (face X i) (face Y i) (map f) :=
  .of_bot (.id_vert f) (face_square f i).symm (pb f)

lemma pull_coord (f : X ⟶ Y) (i : Fin 2) :
    (coord Y i).pull (map f) = coord X i := rfl

end ProjLine
end OAI.NumberTheory.Langlands.AG
