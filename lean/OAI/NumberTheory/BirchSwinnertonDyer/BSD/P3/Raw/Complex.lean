module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsSystems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.ComplexY
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldExact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat

open Stars
variable {C : P4.Context}
    {n m k : Node} {S : Finset Nat.Primes}

lemma Transport.regularVC (X : Transport n) (c : Child) (D : Sheet C) :
    Regular (X.system (D.venueC c n)) (n.base C.model.axes) :=
  X.regular _ (D.testsVC n X.A c).2.1 (D.testsVC n X.A c).1

namespace Station
variable (X : Station n)

lemma shrinkC (c : Child) (D : Sheet C) : AcyclicShrink (X.systemC c D) :=
  X.transport.shrink _ (D.testsVC n X.A c).2.1

lemma subdivisionC (c : Child) (D : Sheet C) : Subdivision (X.systemC c D) :=
  X.transport.subdivision _ (D.testsVC n X.A c).1

lemma regularC (c : Child) (D : Sheet C) : Regular (X.systemC c D) (n.base C.model.axes) :=
  X.transport.regularVC c D

lemma regularProC (c : Child) (D : Sheet C) :
    Regular (X.systemC c D ⋙ Pro.const) (n.base C.model.axes) :=
  (X.regularC c D).post Pro.const

def foldC (c : Child) (D : Sheet C) : Fold Pro.const (X.systemC c D) :=
  Fold.choose ((X.subdivisionC c D).post _)

abbrev limitC (c : Child) (D : Sheet C) := (X.foldC c D).limit

/-- Formal pro facesC. -/
abbrev facesC (c : Child) (D : Sheet C) : Finset ℝ ⥤ Formal.PIP C := (X.foldC c D).faces

/-- The complexC at a finite block. -/
abbrev complexC (c : Child) (D : Sheet C) (J : Finset ℝ) : CochainComplex (Formal.PIP C) ℤ :=
  (faceCochain (-1) J).obj (X.facesC c D)

/-- Projection to a star. Definitionally the projection of
`X.limitC c D` (or `X.foldC c D`). -/
abbrev projC (c : Child) (D : Sheet C) {s} (a : Wheel C n) (ha : s ⊆ a.val.face) :
    (X.facesC c D).obj s ⟶ Pro.const.obj ((X.systemC c D).obj a) :=
  (X.limitC c D).proj a ha

lemma hom_extC (c : Child) (D : Sheet C) {s} {T : Formal.PIP C} {f g : T ⟶ (X.facesC c D).obj s}
    (h : ∀ a (e : a.val.face = s), f ≫ X.projC c D a e.ge = g ≫ X.projC c D a e.ge) : f = g :=
  (X.foldC c D).hom_ext h

lemma epi_projC (c : Child) (D : Sheet C) {s} (a : Wheel C n) (e : a.val.face = s) :
    Epi (X.projC c D a e.ge) :=
  (X.foldC c D).epi_proj (X.regularC c D) s a e

@[reassoc] lemma res_projC (c : Child) (D : Sheet C) {s t} (f : s ⟶ t)
    (a : Wheel C n) (ha : t ⊆ a.val.face) :
    (X.facesC c D).map f ≫ X.projC c D a ha = X.projC c D a ((leOfHom f).trans ha) :=
  (X.foldC c D).res_proj (leOfHom f) a ha

@[reassoc] lemma proj_resC (c : Child) (D : Sheet C) {s} {a b : Wheel C n} (f : a ⟶ b) (ha : s ⊆ a.val.face) :
    X.projC c D a ha ≫ Pro.const.map ((X.systemC c D).map f) =
      X.projC c D b (ha.trans (leOfHom f).1) :=
  (X.foldC c D).proj_res f ha

variable {I J K : Finset ℝ}

abbrev omitC (c : Child) (D : Sheet C) (h : I ⊆ J) : X.complexC c D J ⟶ X.complexC c D I :=
  (faceRes (-1) h).app (X.facesC c D)

lemma omit_reflC (c : Child) (D : Sheet C) (J) : X.omitC c D (Finset.Subset.refl J) = 𝟙 _ :=
  NatTrans.congr_app (faceRes_id _) _

lemma omit_transC (c : Child) (D : Sheet C) (h : I ⊆ J) (i : J ⊆ K) :
    X.omitC c D (h.trans i) = X.omitC c D i ≫ X.omitC c D h :=
  (faceRes_app_comp _ _ h i).symm

end Station

namespace Route

variable {X : Station n} {Y : Station m} {Z : Station k}
  (r : Route X Y) (s : Route Y Z)

abbrev faceMapC (c : Child) (D : Sheet C) : X.facesC c D ⟶ Y.facesC c D :=
  (X.foldC c D).map (Y.foldC c D) r.change.le (r.systemMapC c D)

lemma refl_faceMapC (X : Station n) (c : Child) (D : Sheet C) : (refl X).faceMapC c D = 𝟙 _ := by
  unfold faceMapC; rw [refl_systemMapC, Fold.map_id]

lemma trans_faceMapC (c : Child) (D : Sheet C) :
    (r.trans s).faceMapC c D = r.faceMapC c D ≫ s.faceMapC c D := by
  unfold faceMapC; rw [trans_systemMapC]
  exact (X.foldC c D).map_comp (Y.foldC c D) (Z.foldC c D) r.change.le s.change.le
    (r.systemMapC c D) (s.systemMapC c D)

@[reassoc] lemma faceMap_projC (c : Child) (D : Sheet C) (t) (a : Wheel C n) (ha : t ⊆ a.val.face) :
    (r.faceMapC c D).app t ≫ Y.projC c D (a.up r.change.le) ha =
      X.projC c D a ha ≫ Pro.const.map ((r.systemMapC c D).app a) :=
  (X.foldC c D).map_proj (Y.foldC c D) _ _ t a ha

lemma faceMap_congrC {c : Child} {D : Sheet C} (r' : Route X Y) (h : r.systemMapC c D = r'.systemMapC c D) :
    r.faceMapC c D = r'.faceMapC c D :=
  congrArg ((X.foldC c D).map (Y.foldC c D) r.change.le) h

abbrev complexMapC (c : Child) (D : Sheet C) (J) : X.complexC c D J ⟶ Y.complexC c D J :=
  (faceCochain (-1) J).map (r.faceMapC c D)

lemma refl_complexMapC (X : Station n) (c : Child) (D : Sheet C) (J) :
    (refl X).complexMapC c D J = 𝟙 _ := by
  unfold complexMapC; rw [refl_faceMapC, CategoryTheory.Functor.map_id]

lemma trans_complexMapC (c : Child) (D : Sheet C) (J) :
    (r.trans s).complexMapC c D J = r.complexMapC c D J ≫ s.complexMapC c D J := by
  unfold complexMapC
  rw [trans_faceMapC, Functor.map_comp]

lemma complexMap_congrC {c : Child} {D : Sheet C} (r' : Route X Y) (h : r.faceMapC c D = r'.faceMapC c D) (J) :
    r.complexMapC c D J = r'.complexMapC c D J :=
  congrArg (faceCochain (-1) J).map h

@[reassoc] lemma complexMap_omitC (c : Child) (D : Sheet C) {I J} (h : I ⊆ J) :
    r.complexMapC c D J ≫ Y.omitC c D h = X.omitC c D h ≫ r.complexMapC c D I :=
  (faceRes (-1) h).naturality _

end Route

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat n ι) (c : Child) (D : Sheet C) (r : Dial ι T)
  {L M N : FRep T}

abbrev facesC : FRep T ⥤ Finset ℝ ⥤ Formal.PIP C :=
  Fold.functor (s.systemC c D r) fun M => (s.station r M).foldC c D

lemma faces_objC (M : FRep T) :
    (s.facesC c D r).obj M = (s.station r M).facesC c D := rfl

lemma faces_mapC (f : M ⟶ N) :
    (s.facesC c D r).map f = (s.coeff r f).faceMapC c D := rfl

instance : (s.facesC c D r).Additive :=
  Fold.functor_additive _ _

lemma faces_isSESC {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.facesC c D r).map f) ((s.facesC c D r).map g) :=
  ((s.station r L).foldC c D).isSES ((s.station r M).foldC c D)
    ((s.station r N).foldC c D) ((s.station r L).regularC c D) (s.system_isSESC c D r h)

abbrev complexC (J : Finset ℝ) : FRep T ⥤ CochainComplex (Formal.PIP C) ℤ :=
  s.facesC c D r ⋙ faceCochain (-1) J

lemma complex_objC (J) (M : FRep T) :
    (s.complexC c D r J).obj M = (s.station r M).complexC c D J := rfl

lemma complex_mapC (J) (f : M ⟶ N) :
    (s.complexC c D r J).map f = (s.coeff r f).complexMapC c D J := rfl

lemma complex_isSESC (J) {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.complexC c D r J).map f) ((s.complexC c D r J).map g) :=
  (s.faces_isSESC c D r h).map (faceCochain (-1) J)

abbrev omitC {I J} (h : I ⊆ J) : s.complexC c D r J ⟶ s.complexC c D r I :=
  Functor.whiskerLeft _ (faceRes (-1) h)

end Seat

/-! ### Principal version -/

lemma Transport.regularYC (X : Transport (Node.glob S)) (c : Child) (D : Sheet C) :
    Regular (X.system (D.venueYC c S)) ((Node.glob S).base C.model.axes) :=
  X.regular _ (D.testsYC S X.A c).2.1 (D.testsYC S X.A c).1

namespace Station
variable (X : Station (Node.glob S))

lemma shrinkYC (c : Child) (D : Sheet C) : AcyclicShrink (X.systemYC c D) :=
  X.transport.shrink _ (D.testsYC S X.A c).2.1

lemma subdivisionYC (c : Child) (D : Sheet C) : Subdivision (X.systemYC c D) :=
  X.transport.subdivision _ (D.testsYC S X.A c).1

lemma regularYC (c : Child) (D : Sheet C) : Regular (X.systemYC c D) ((Node.glob S).base C.model.axes) :=
  X.transport.regularYC c D

lemma regularProYC (c : Child) (D : Sheet C) :
    Regular (X.systemYC c D ⋙ Pro.const) ((Node.glob S).base C.model.axes) :=
  (X.regularYC c D).post Pro.const

def foldYC (c : Child) (D : Sheet C) : Fold Pro.const (X.systemYC c D) :=
  Fold.choose ((X.subdivisionYC c D).post _)

abbrev limitYC (c : Child) (D : Sheet C) := (X.foldYC c D).limit

/-- Formal pro facesYC. -/
abbrev facesYC (c : Child) (D : Sheet C) : Finset ℝ ⥤ Formal.PIP C := (X.foldYC c D).faces

/-- The complexYC at a finite block. -/
abbrev complexYC (c : Child) (D : Sheet C) (J : Finset ℝ) : CochainComplex (Formal.PIP C) ℤ :=
  (faceCochain (-1) J).obj (X.facesYC c D)

/-- Projection to a star. Definitionally the projection of
`X.limitYC c D` (or `X.foldYC c D`). -/
abbrev projYC (c : Child) (D : Sheet C) {s} (a : Wheel C (Node.glob S)) (ha : s ⊆ a.val.face) :
    (X.facesYC c D).obj s ⟶ Pro.const.obj ((X.systemYC c D).obj a) :=
  (X.limitYC c D).proj a ha

lemma hom_extYC (c : Child) (D : Sheet C) {s} {T : Formal.PIP C} {f g : T ⟶ (X.facesYC c D).obj s}
    (h : ∀ a (e : a.val.face = s), f ≫ X.projYC c D a e.ge = g ≫ X.projYC c D a e.ge) : f = g :=
  (X.foldYC c D).hom_ext h

lemma epi_projYC (c : Child) (D : Sheet C) {s} (a : Wheel C (Node.glob S)) (e : a.val.face = s) :
    Epi (X.projYC c D a e.ge) :=
  (X.foldYC c D).epi_proj (X.regularYC c D) s a e

@[reassoc] lemma res_projYC (c : Child) (D : Sheet C) {s t} (f : s ⟶ t)
    (a : Wheel C (Node.glob S)) (ha : t ⊆ a.val.face) :
    (X.facesYC c D).map f ≫ X.projYC c D a ha = X.projYC c D a ((leOfHom f).trans ha) :=
  (X.foldYC c D).res_proj (leOfHom f) a ha

@[reassoc] lemma projY_resC (c : Child) (D : Sheet C) {s} {a b : Wheel C (Node.glob S)} (f : a ⟶ b) (ha : s ⊆ a.val.face) :
    X.projYC c D a ha ≫ Pro.const.map ((X.systemYC c D).map f) =
      X.projYC c D b (ha.trans (leOfHom f).1) :=
  (X.foldYC c D).proj_res f ha

variable {I J K : Finset ℝ}

abbrev omitYC (c : Child) (D : Sheet C) (h : I ⊆ J) : X.complexYC c D J ⟶ X.complexYC c D I :=
  (faceRes (-1) h).app (X.facesYC c D)

lemma omitY_reflC (c : Child) (D : Sheet C) (J) : X.omitYC c D (Finset.Subset.refl J) = 𝟙 _ :=
  NatTrans.congr_app (faceRes_id _) _

lemma omitY_transC (c : Child) (D : Sheet C) (h : I ⊆ J) (i : J ⊆ K) :
    X.omitYC c D (h.trans i) = X.omitYC c D i ≫ X.omitYC c D h :=
  (faceRes_app_comp _ _ h i).symm

end Station

namespace Route

variable {X : Station (Node.glob S)} {Y : Station (Node.glob S)} {Z : Station (Node.glob S)}
  (r : Route X Y) (s : Route Y Z)

abbrev faceMapYC (c : Child) (D : Sheet C) : X.facesYC c D ⟶ Y.facesYC c D :=
  (X.foldYC c D).map (Y.foldYC c D) r.change.le (r.systemMapYC c D)

lemma refl_faceMapYC (X : Station (Node.glob S)) (c : Child) (D : Sheet C) : (refl X).faceMapYC c D = 𝟙 _ := by
  unfold faceMapYC; rw [refl_systemMapYC, Fold.map_id]

lemma trans_faceMapYC (c : Child) (D : Sheet C) :
    (r.trans s).faceMapYC c D = r.faceMapYC c D ≫ s.faceMapYC c D := by
  unfold faceMapYC; rw [trans_systemMapYC]
  exact (X.foldYC c D).map_comp (Y.foldYC c D) (Z.foldYC c D) r.change.le s.change.le
    (r.systemMapYC c D) (s.systemMapYC c D)

@[reassoc] lemma faceMapY_projYC (c : Child) (D : Sheet C) (t) (a : Wheel C (Node.glob S)) (ha : t ⊆ a.val.face) :
    (r.faceMapYC c D).app t ≫ Y.projYC c D a ha =
      X.projYC c D a ha ≫ Pro.const.map ((r.systemMapYC c D).app a) :=
  (X.foldYC c D).map_proj (Y.foldYC c D) _ _ t a ha

lemma faceMapY_congrC {c : Child} {D : Sheet C} (r' : Route X Y) (h : r.systemMapYC c D = r'.systemMapYC c D) :
    r.faceMapYC c D = r'.faceMapYC c D :=
  congrArg ((X.foldYC c D).map (Y.foldYC c D) r.change.le) h

abbrev complexMapYC (c : Child) (D : Sheet C) (J) : X.complexYC c D J ⟶ Y.complexYC c D J :=
  (faceCochain (-1) J).map (r.faceMapYC c D)

lemma refl_complexMapYC (X : Station (Node.glob S)) (c : Child) (D : Sheet C) (J) :
    (refl X).complexMapYC c D J = 𝟙 _ := by
  unfold complexMapYC; rw [refl_faceMapYC, CategoryTheory.Functor.map_id]

lemma trans_complexMapYC (c : Child) (D : Sheet C) (J) :
    (r.trans s).complexMapYC c D J = r.complexMapYC c D J ≫ s.complexMapYC c D J := by
  unfold complexMapYC
  rw [trans_faceMapYC, Functor.map_comp]

lemma complexMapY_congrC {c : Child} {D : Sheet C} (r' : Route X Y) (h : r.faceMapYC c D = r'.faceMapYC c D) (J) :
    r.complexMapYC c D J = r'.complexMapYC c D J :=
  congrArg (faceCochain (-1) J).map h

@[reassoc] lemma complexMapY_omitYC (c : Child) (D : Sheet C) {I J} (h : I ⊆ J) :
    r.complexMapYC c D J ≫ Y.omitYC c D h = X.omitYC c D h ≫ r.complexMapYC c D I :=
  (faceRes (-1) h).naturality _

end Route

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat (Node.glob S) ι) (c : Child) (D : Sheet C) (r : Dial ι T)
  {L M N : FRep T}

abbrev facesYC : FRep T ⥤ Finset ℝ ⥤ Formal.PIP C :=
  Fold.functor (s.systemYC c D r) fun M => (s.station r M).foldYC c D

lemma facesY_objC (M : FRep T) :
    (s.facesYC c D r).obj M = (s.station r M).facesYC c D := rfl

lemma facesY_mapC (f : M ⟶ N) :
    (s.facesYC c D r).map f = (s.coeff r f).faceMapYC c D := rfl

instance : (s.facesYC c D r).Additive :=
  Fold.functor_additive _ _

lemma facesY_isSESC {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.facesYC c D r).map f) ((s.facesYC c D r).map g) :=
  ((s.station r L).foldYC c D).isSES ((s.station r M).foldYC c D)
    ((s.station r N).foldYC c D) ((s.station r L).regularYC c D) (s.systemY_isSESC c D r h)

abbrev complexYC (J : Finset ℝ) : FRep T ⥤ CochainComplex (Formal.PIP C) ℤ :=
  s.facesYC c D r ⋙ faceCochain (-1) J

lemma complexY_objC (J) (M : FRep T) :
    (s.complexYC c D r J).obj M = (s.station r M).complexYC c D J := rfl

lemma complexY_mapC (J) (f : M ⟶ N) :
    (s.complexYC c D r J).map f = (s.coeff r f).complexMapYC c D J := rfl

lemma complexY_isSESC (J) {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.complexYC c D r J).map f) ((s.complexYC c D r J).map g) :=
  (s.facesY_isSESC c D r h).map (faceCochain (-1) J)

abbrev omitYC {I J} (h : I ⊆ J) : s.complexYC c D r J ⟶ s.complexYC c D r I :=
  Functor.whiskerLeft _ (faceRes (-1) h)

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
