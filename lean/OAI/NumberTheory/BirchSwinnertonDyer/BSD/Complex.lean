module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationSystems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.IndExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Retract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Station cochains

From the station systems to pro faces and the complex on each block,
functoriality and exactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits

instance proSums_station {C : Type*} [Category* C] [Abelian C] :
    HasFiniteBiproducts (Pro C) := Abelian.hasFiniteBiproducts

namespace faceCochain

variable {ι : Type*} [LinearOrder ι] {C : Type*} [Category* C]
  (d : ℤ) (J : Finset ι)

instance [Preadditive C] [HasFiniteBiproducts C] :
    (faceCochain (C := C) d J).Additive := by
  unfold faceCochain
  infer_instance

variable [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

instance : PreservesFiniteLimits (faceCochain (C := C) d J) := by
  unfold faceCochain
  infer_instance

instance : PreservesFiniteColimits (faceCochain (C := C) d J) := by
  unfold faceCochain
  infer_instance

lemma ses {X Y Z : Finset ι ⥤ C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ s : Faces J, IsSES (f.app s.val) (g.app s.val)) :
    IsSES ((faceCochain d J).map f) ((faceCochain d J).map g) :=
  (IsSES.of_app (i := Functor.whiskerLeft (faceIncl J) f)
    (p := Functor.whiskerLeft (faceIncl J) g) h).map ((simplex J).offset d).cochainFunctor

end faceCochain

end BSD.SharedCat

namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {D E F : Sheet C}
variable {n m k : Node}
open Stars

section

namespace Transport

variable {A : Type*} [Category* A] [Abelian A] {live : Set ℝ}
    (X : Transport n) (P : Venue live A n)

private def shrinkRetract : ShrinkRetract (X.system P) (P.plain X.A) where
  retract a := (X.split P a).retract
  comm f := X.retract_comm P f

lemma shrink (h : AcyclicShrink (P.plain X.A)) :
    AcyclicShrink (X.system P) :=
  (X.shrinkRetract P).acyclicShrink h

lemma subdivision (h : Subdivision (P.plain X.A)) :
    Subdivision (X.system P) :=
  (X.shrinkRetract P).subdivision h

lemma regular (h : AcyclicShrink (P.plain X.A)) (hs : Subdivision (P.plain X.A)) :
    Regular (X.system P) (n.base live) :=
  (X.shrink P h).regular (n.domain _) (X.subdivision P hs)

end Transport

end

lemma Transport.regularV (X : Transport n) (D : Sheet C) :
    Regular (X.system (D.venue n)) (n.base C.model.axes) :=
  X.regular _ (D.testsV n X.A 1).shrink (D.subdivisionV n X.A)

namespace Station
variable (X : Station n)

lemma shrink (D : Sheet C) : AcyclicShrink (X.system D) :=
  X.transport.shrink _ (D.testsV n X.A 1).shrink

lemma subdivision (D : Sheet C) : Subdivision (X.system D) :=
  X.transport.subdivision _ (D.subdivisionV n X.A)

lemma regular (D : Sheet C) : Regular (X.system D) (n.base C.model.axes) :=
  X.transport.regularV D

lemma regularPro (D : Sheet C) :
    Regular (X.system D ⋙ Pro.const) (n.base C.model.axes) :=
  (X.regular D).post Pro.const

def fold (D : Sheet C) : Fold Pro.const (X.system D) :=
  Fold.choose ((X.subdivision D).post _)

abbrev limit (D : Sheet C) := (X.fold D).limit

/-- Formal pro faces. -/
abbrev faces (D : Sheet C) : Finset ℝ ⥤ Book C := (X.fold D).faces

/-- The complex at a finite block. -/
abbrev complex (D : Sheet C) (J : Finset ℝ) : CochainComplex (Book C) ℤ :=
  (faceCochain (-1) J).obj (X.faces D)

/-- Projection to a star. Definitionally the projection of
`X.limit D` (or `X.fold D`). -/
abbrev proj (D : Sheet C) {s} (a : Wheel C n) (ha : s ⊆ a.val.face) :
    (X.faces D).obj s ⟶ Pro.const.obj ((X.system D).obj a) :=
  (X.limit D).proj a ha

lemma hom_ext (D : Sheet C) {s} {T : Book C} {f g : T ⟶ (X.faces D).obj s}
    (h : ∀ a (e : a.val.face = s), f ≫ X.proj D a e.ge = g ≫ X.proj D a e.ge) : f = g :=
  (X.fold D).hom_ext h

lemma epi_proj (D : Sheet C) {s} (a : Wheel C n) (e : a.val.face = s) :
    Epi (X.proj D a e.ge) :=
  (X.fold D).epi_proj (X.regular D) s a e

@[reassoc] lemma res_proj (D : Sheet C) {s t} (f : s ⟶ t)
    (a : Wheel C n) (ha : t ⊆ a.val.face) :
    (X.faces D).map f ≫ X.proj D a ha = X.proj D a ((leOfHom f).trans ha) :=
  (X.fold D).res_proj (leOfHom f) a ha

@[reassoc] lemma proj_res (D : Sheet C) {s} {a b : Wheel C n} (f : a ⟶ b) (ha : s ⊆ a.val.face) :
    X.proj D a ha ≫ Pro.const.map ((X.system D).map f) =
      X.proj D b (ha.trans (leOfHom f).1) :=
  (X.fold D).proj_res f ha

abbrev faceInc (d : D ≤ E) : X.faces D ⟶ X.faces E :=
  (X.fold D).map (X.fold E) le_rfl (X.systemInc d)

@[reassoc] lemma faceInc_proj (d : D ≤ E) (s a) (ha : s ⊆ a.val.face) :
    (X.faceInc d).app s ≫ X.proj E a ha =
      X.proj D a ha ≫ Pro.const.map ((X.systemInc d).app a) :=
  (X.fold D).map_proj (X.fold E) le_rfl _ s a ha

lemma faceInc_refl (D : Sheet C) : X.faceInc (le_refl D) = 𝟙 _ := by
  unfold faceInc; rw [X.systemInc_refl, Fold.map_id]

lemma faceInc_trans (d : D ≤ E) (e : E ≤ F) :
    X.faceInc (d.trans e) = X.faceInc d ≫ X.faceInc e := by
  unfold faceInc; rw [X.systemInc_trans]
  exact (X.fold D).map_comp (X.fold E) (X.fold F) le_rfl le_rfl (X.systemInc d) (X.systemInc e)

abbrev complexInc (d : D ≤ E) (J) : X.complex D J ⟶ X.complex E J :=
  (faceCochain (-1) J).map (X.faceInc d)

lemma complexInc_refl (D : Sheet C) (J) : X.complexInc (le_refl D) J = 𝟙 _ := by
  unfold complexInc; rw [X.faceInc_refl, CategoryTheory.Functor.map_id]

lemma complexInc_trans (d : D ≤ E) (e : E ≤ F) (J) :
    X.complexInc (d.trans e) J = X.complexInc d J ≫ X.complexInc e J := by
  unfold complexInc; rw [X.faceInc_trans, Functor.map_comp]

variable {I J K : Finset ℝ}

abbrev «omit» (D : Sheet C) (h : I ⊆ J) : X.complex D J ⟶ X.complex D I :=
  (faceRes (-1) h).app (X.faces D)

lemma omit_refl (D : Sheet C) (J) : X.omit D (Finset.Subset.refl J) = 𝟙 _ :=
  NatTrans.congr_app (faceRes_id _) _

lemma omit_trans (D : Sheet C) (h : I ⊆ J) (i : J ⊆ K) :
    X.omit D (h.trans i) = X.omit D i ≫ X.omit D h :=
  (faceRes_app_comp _ _ h i).symm

@[reassoc] lemma complexInc_omit (d : D ≤ E) (h : I ⊆ J) :
    X.complexInc d J ≫ X.omit E h = X.omit D h ≫ X.complexInc d I :=
  (faceRes (-1) h).naturality _

end Station

namespace Route

variable {X : Station n} {Y : Station m} {Z : Station k}
  (r : Route X Y) (s : Route Y Z)

abbrev faceMap (D : Sheet C) : X.faces D ⟶ Y.faces D :=
  (X.fold D).map (Y.fold D) r.change.le (r.systemMap D)

lemma refl_faceMap (X : Station n) (D : Sheet C) : (refl X).faceMap D = 𝟙 _ :=
  X.faceInc_refl D

lemma trans_faceMap (D : Sheet C) :
    (r.trans s).faceMap D = r.faceMap D ≫ s.faceMap D := by
  unfold faceMap; rw [trans_systemMap]
  exact (X.fold D).map_comp (Y.fold D) (Z.fold D) r.change.le s.change.le
    (r.systemMap D) (s.systemMap D)

@[reassoc] lemma faceMap_proj (D : Sheet C) (t) (a : Wheel C n) (ha : t ⊆ a.val.face) :
    (r.faceMap D).app t ≫ Y.proj D (a.up r.change.le) ha =
      X.proj D a ha ≫ Pro.const.map ((r.systemMap D).app a) :=
  (X.fold D).map_proj (Y.fold D) _ _ t a ha

@[reassoc] lemma faceInc (d : D ≤ E) :
    X.faceInc d ≫ r.faceMap E = r.faceMap D ≫ Y.faceInc d := by
  exact ((X.fold D).map_comp (X.fold E) (Y.fold E) le_rfl r.change.le
    (X.systemInc d) (r.systemMap E)).symm.trans <|
      (congrArg ((X.fold D).map (Y.fold E) r.change.le) (r.systemInc d)).trans <|
        (X.fold D).map_comp (Y.fold D) (Y.fold E) r.change.le le_rfl
          (r.systemMap D) (Y.systemInc d)

lemma faceMap_congr (r' : Route X Y) (h : r.systemMap D = r'.systemMap D) :
    r.faceMap D = r'.faceMap D :=
  congrArg ((X.fold D).map (Y.fold D) r.change.le) h

abbrev complexMap (D : Sheet C) (J) : X.complex D J ⟶ Y.complex D J :=
  (faceCochain (-1) J).map (r.faceMap D)

lemma refl_complexMap (X : Station n) (D : Sheet C) (J) :
    (refl X).complexMap D J = 𝟙 _ :=
  X.complexInc_refl D J

lemma trans_complexMap (D : Sheet C) (J) :
    (r.trans s).complexMap D J = r.complexMap D J ≫ s.complexMap D J := by
  unfold complexMap
  rw [trans_faceMap, Functor.map_comp]

lemma complexMap_congr (r' : Route X Y) (h : r.faceMap D = r'.faceMap D) (J) :
    r.complexMap D J = r'.complexMap D J :=
  congrArg (faceCochain (-1) J).map h

@[reassoc] lemma complexInc (d : D ≤ E) (J) :
    X.complexInc d J ≫ r.complexMap E J = r.complexMap D J ≫ Y.complexInc d J := by
  unfold complexMap Station.complexInc
  rw [← Functor.map_comp, r.faceInc, Functor.map_comp]

@[reassoc] lemma complexMap_omit (D : Sheet C) {I J} (h : I ⊆ J) :
    r.complexMap D J ≫ Y.omit D h = X.omit D h ≫ r.complexMap D I :=
  (faceRes (-1) h).naturality _

end Route

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat n ι) (D : Sheet C) (r : Dial ι T)
  {L M N : FRep T}

abbrev faces : FRep T ⥤ Finset ℝ ⥤ Book C :=
  Fold.functor (s.system D r) fun M => (s.station r M).fold D

lemma faces_obj (M : FRep T) :
    (s.faces D r).obj M = (s.station r M).faces D := rfl

lemma faces_map (f : M ⟶ N) :
    (s.faces D r).map f = (s.coeff r f).faceMap D := rfl

instance : (s.faces D r).Additive :=
  Fold.functor_additive _ _

lemma faces_isSES {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.faces D r).map f) ((s.faces D r).map g) :=
  ((s.station r L).fold D).isSES ((s.station r M).fold D)
    ((s.station r N).fold D) ((s.station r L).regular D) (s.system_isSES D r h)

abbrev complex (J : Finset ℝ) : FRep T ⥤ CochainComplex (Book C) ℤ :=
  s.faces D r ⋙ faceCochain (-1) J

lemma complex_obj (J) (M : FRep T) :
    (s.complex D r J).obj M = (s.station r M).complex D J := rfl

lemma complex_map (J) (f : M ⟶ N) :
    (s.complex D r J).map f = (s.coeff r f).complexMap D J := rfl

lemma complex_isSES (J) {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.complex D r J).map f) ((s.complex D r J).map g) :=
  (s.faces_isSES D r h).map (faceCochain (-1) J)

abbrev «omit» {I J} (h : I ⊆ J) : s.complex D r J ⟶ s.complex D r I :=
  Functor.whiskerLeft _ (faceRes (-1) h)

variable {D}

abbrev faceInc (d : D ≤ E) : s.faces D r ⟶ s.faces E r where
  app M := (s.station r M).faceInc d
  naturality _ _ f := ((s.coeff r f).faceInc d).symm

abbrev complexInc (d : D ≤ E) (J) :
    s.complex D r J ⟶ s.complex E r J :=
  Functor.whiskerRight (s.faceInc r d) _

end Seat

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
