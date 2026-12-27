module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsY
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldExact

/-!
# Principal station complexes

The construction mirrors Complex. Same grading (vertices in degree
zero). Thus the version used to access compact supports is shifted
(cofiber here versus fiber).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {C : P4.Context} {D E F : Sheet C} {S : Finset Nat.Primes}

lemma Transport.regularY (X : Transport (Node.glob S)) (D : Sheet C) :
    Regular (X.system (D.venueY S)) ((Node.glob S).base C.model.axes) :=
  X.regular _ (D.testsY S X.A 1).shrink (D.subdivisionY S X.A)

namespace Station
variable (X : Station (Node.glob S))

lemma shrinkY (D : Sheet C) : AcyclicShrink (X.systemY D) :=
  X.transport.shrink _ (D.testsY S X.A 1).shrink

lemma subdivisionY (D : Sheet C) : Subdivision (X.systemY D) :=
  X.transport.subdivision _ (D.subdivisionY S X.A)

lemma regularY (D : Sheet C) : Regular (X.systemY D) ((Node.glob S).base C.model.axes) :=
  X.transport.regularY D

lemma regularProY (D : Sheet C) :
    Regular (X.systemY D ⋙ Pro.const) ((Node.glob S).base C.model.axes) :=
  (X.regularY D).post Pro.const

def foldY (D : Sheet C) : Fold Pro.const (X.systemY D) :=
  Fold.choose ((X.subdivisionY D).post _)

abbrev limitY (D : Sheet C) := (X.foldY D).limit

/-- Formal pro facesY. -/
abbrev facesY (D : Sheet C) : Finset ℝ ⥤ Book C := (X.foldY D).faces

/-- The complexY at a finite block. -/
abbrev complexY (D : Sheet C) (J : Finset ℝ) : CochainComplex (Book C) ℤ :=
  (faceCochain (-1) J).obj (X.facesY D)

/-- Projection to a star. Definitionally the projection of
`X.limitY D` (or `X.foldY D`). -/
abbrev projY (D : Sheet C) {s} (a : Wheel C (Node.glob S)) (ha : s ⊆ a.val.face) :
    (X.facesY D).obj s ⟶ Pro.const.obj ((X.systemY D).obj a) :=
  (X.limitY D).proj a ha

lemma hom_extY (D : Sheet C) {s} {T : Book C} {f g : T ⟶ (X.facesY D).obj s}
    (h : ∀ a (e : a.val.face = s), f ≫ X.projY D a e.ge = g ≫ X.projY D a e.ge) : f = g :=
  (X.foldY D).hom_ext h

lemma epi_projY (D : Sheet C) {s} (a : Wheel C (Node.glob S)) (e : a.val.face = s) :
    Epi (X.projY D a e.ge) :=
  (X.foldY D).epi_proj (X.regularY D) s a e

@[reassoc] lemma res_projY (D : Sheet C) {s t} (f : s ⟶ t)
    (a : Wheel C (Node.glob S)) (ha : t ⊆ a.val.face) :
    (X.facesY D).map f ≫ X.projY D a ha = X.projY D a ((leOfHom f).trans ha) :=
  (X.foldY D).res_proj (leOfHom f) a ha

@[reassoc] lemma projY_res (D : Sheet C) {s} {a b : Wheel C (Node.glob S)} (f : a ⟶ b) (ha : s ⊆ a.val.face) :
    X.projY D a ha ≫ Pro.const.map ((X.systemY D).map f) =
      X.projY D b (ha.trans (leOfHom f).1) :=
  (X.foldY D).proj_res f ha

abbrev faceIncY (d : D ≤ E) : X.facesY D ⟶ X.facesY E :=
  (X.foldY D).map (X.foldY E) le_rfl (X.systemIncY d)

@[reassoc] lemma faceIncY_projY (d : D ≤ E) (s a) (ha : s ⊆ a.val.face) :
    (X.faceIncY d).app s ≫ X.projY E a ha =
      X.projY D a ha ≫ Pro.const.map ((X.systemIncY d).app a) :=
  (X.foldY D).map_proj (X.foldY E) le_rfl _ s a ha

lemma faceIncY_refl (D : Sheet C) : X.faceIncY (le_refl D) = 𝟙 _ := by
  unfold faceIncY; rw [X.systemIncY_refl, Fold.map_id]

lemma faceIncY_trans (d : D ≤ E) (e : E ≤ F) :
    X.faceIncY (d.trans e) = X.faceIncY d ≫ X.faceIncY e := by
  unfold faceIncY; rw [X.systemIncY_trans]
  exact (X.foldY D).map_comp (X.foldY E) (X.foldY F) le_rfl le_rfl (X.systemIncY d) (X.systemIncY e)

abbrev complexIncY (d : D ≤ E) (J) : X.complexY D J ⟶ X.complexY E J :=
  (faceCochain (-1) J).map (X.faceIncY d)

lemma complexIncY_refl (D : Sheet C) (J) : X.complexIncY (le_refl D) J = 𝟙 _ := by
  unfold complexIncY; rw [X.faceIncY_refl, CategoryTheory.Functor.map_id]

lemma complexIncY_trans (d : D ≤ E) (e : E ≤ F) (J) :
    X.complexIncY (d.trans e) J = X.complexIncY d J ≫ X.complexIncY e J := by
  unfold complexIncY; rw [X.faceIncY_trans, Functor.map_comp]

variable {I J K : Finset ℝ}

abbrev omitY (D : Sheet C) (h : I ⊆ J) : X.complexY D J ⟶ X.complexY D I :=
  (faceRes (-1) h).app (X.facesY D)

lemma omitY_refl (D : Sheet C) (J) : X.omitY D (Finset.Subset.refl J) = 𝟙 _ :=
  NatTrans.congr_app (faceRes_id _) _

lemma omitY_trans (D : Sheet C) (h : I ⊆ J) (i : J ⊆ K) :
    X.omitY D (h.trans i) = X.omitY D i ≫ X.omitY D h :=
  (faceRes_app_comp _ _ h i).symm

@[reassoc] lemma complexIncY_omitY (d : D ≤ E) (h : I ⊆ J) :
    X.complexIncY d J ≫ X.omitY E h = X.omitY D h ≫ X.complexIncY d I :=
  (faceRes (-1) h).naturality _

end Station

namespace Route

variable {X : Station (Node.glob S)} {Y : Station (Node.glob S)} {Z : Station (Node.glob S)}
  (r : Route X Y) (s : Route Y Z)

abbrev faceMapY (D : Sheet C) : X.facesY D ⟶ Y.facesY D :=
  (X.foldY D).map (Y.foldY D) r.change.le (r.systemMapY D)

lemma refl_faceMapY (X : Station (Node.glob S)) (D : Sheet C) : (refl X).faceMapY D = 𝟙 _ :=
  X.faceIncY_refl D

lemma trans_faceMapY (D : Sheet C) :
    (r.trans s).faceMapY D = r.faceMapY D ≫ s.faceMapY D := by
  unfold faceMapY; rw [trans_systemMapY]
  exact (X.foldY D).map_comp (Y.foldY D) (Z.foldY D) r.change.le s.change.le
    (r.systemMapY D) (s.systemMapY D)

@[reassoc] lemma faceMapY_projY (D : Sheet C) (t) (a : Wheel C (Node.glob S)) (ha : t ⊆ a.val.face) :
    (r.faceMapY D).app t ≫ Y.projY D a ha =
      X.projY D a ha ≫ Pro.const.map ((r.systemMapY D).app a) :=
  (X.foldY D).map_proj (Y.foldY D) _ _ t a ha

@[reassoc] lemma faceIncY (d : D ≤ E) :
    X.faceIncY d ≫ r.faceMapY E = r.faceMapY D ≫ Y.faceIncY d := by
  exact ((X.foldY D).map_comp (X.foldY E) (Y.foldY E) le_rfl r.change.le
    (X.systemIncY d) (r.systemMapY E)).symm.trans <|
      (congrArg ((X.foldY D).map (Y.foldY E) r.change.le) (r.systemIncY d)).trans <|
        (X.foldY D).map_comp (Y.foldY D) (Y.foldY E) r.change.le le_rfl
          (r.systemMapY D) (Y.systemIncY d)

lemma faceMapY_congr (r' : Route X Y) (h : r.systemMapY D = r'.systemMapY D) :
    r.faceMapY D = r'.faceMapY D :=
  congrArg ((X.foldY D).map (Y.foldY D) r.change.le) h

abbrev complexMapY (D : Sheet C) (J) : X.complexY D J ⟶ Y.complexY D J :=
  (faceCochain (-1) J).map (r.faceMapY D)

lemma refl_complexMapY (X : Station (Node.glob S)) (D : Sheet C) (J) :
    (refl X).complexMapY D J = 𝟙 _ :=
  X.complexIncY_refl D J

lemma trans_complexMapY (D : Sheet C) (J) :
    (r.trans s).complexMapY D J = r.complexMapY D J ≫ s.complexMapY D J := by
  unfold complexMapY
  rw [trans_faceMapY, Functor.map_comp]

lemma complexMapY_congr (r' : Route X Y) (h : r.faceMapY D = r'.faceMapY D) (J) :
    r.complexMapY D J = r'.complexMapY D J :=
  congrArg (faceCochain (-1) J).map h

@[reassoc] lemma complexIncY (d : D ≤ E) (J) :
    X.complexIncY d J ≫ r.complexMapY E J = r.complexMapY D J ≫ Y.complexIncY d J := by
  unfold complexMapY Station.complexIncY
  rw [← Functor.map_comp, r.faceIncY, Functor.map_comp]

@[reassoc] lemma complexMapY_omitY (D : Sheet C) {I J} (h : I ⊆ J) :
    r.complexMapY D J ≫ Y.omitY D h = X.omitY D h ≫ r.complexMapY D I :=
  (faceRes (-1) h).naturality _

end Route

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat (Node.glob S) ι) (D : Sheet C) (r : Dial ι T)
  {L M N : FRep T}

abbrev facesY : FRep T ⥤ Finset ℝ ⥤ Book C :=
  Fold.functor (s.systemY D r) fun M => (s.station r M).foldY D

lemma facesY_obj (M : FRep T) :
    (s.facesY D r).obj M = (s.station r M).facesY D := rfl

lemma facesY_map (f : M ⟶ N) :
    (s.facesY D r).map f = (s.coeff r f).faceMapY D := rfl

instance : (s.facesY D r).Additive :=
  Fold.functor_additive _ _

lemma facesY_isSES {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.facesY D r).map f) ((s.facesY D r).map g) :=
  ((s.station r L).foldY D).isSES ((s.station r M).foldY D)
    ((s.station r N).foldY D) ((s.station r L).regularY D) (s.systemY_isSES D r h)

abbrev complexY (J : Finset ℝ) : FRep T ⥤ CochainComplex (Book C) ℤ :=
  s.facesY D r ⋙ faceCochain (-1) J

lemma complexY_obj (J) (M : FRep T) :
    (s.complexY D r J).obj M = (s.station r M).complexY D J := rfl

lemma complexY_map (J) (f : M ⟶ N) :
    (s.complexY D r J).map f = (s.coeff r f).complexMapY D J := rfl

lemma complexY_isSES (J) {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.complexY D r J).map f) ((s.complexY D r J).map g) :=
  (s.facesY_isSES D r h).map (faceCochain (-1) J)

abbrev omitY {I J} (h : I ⊆ J) : s.complexY D r J ⟶ s.complexY D r I :=
  Functor.whiskerLeft _ (faceRes (-1) h)

variable {D}

abbrev faceIncY (d : D ≤ E) : s.facesY D r ⟶ s.facesY E r where
  app M := (s.station r M).faceIncY d
  naturality _ _ f := ((s.coeff r f).faceIncY d).symm

abbrev complexIncY (d : D ≤ E) (J) :
    s.complexY D r J ⟶ s.complexY E r J :=
  Functor.whiskerRight (s.faceIncY r d) _

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
