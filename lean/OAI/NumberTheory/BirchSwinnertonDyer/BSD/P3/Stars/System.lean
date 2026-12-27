module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Star systems and formal faces

A star system is simply a functor on admissible stars and restriction arrows,
usually `Subtype b.Valid` (all lengths), or `Subtype (b.Short ℓ)` (short).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v u
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {C : Type u} [Category.{v} C]

def restrict (h : p ≤ q) : (Subtype q ⥤ C) ⥤ (Subtype p ⥤ C) :=
  (Functor.whiskeringLeft ..).obj (show Monotone
    (fun x : Subtype p => (⟨x.val,h _ x.property⟩ : Subtype q))
    from fun _ _ le => le).functor

/-- Restriction in system `X` along an arrow between stars.
Written this way to help inference at named stars. -/
def arrow (X : Subtype p ⥤ C) {A B} (h : A ≤ B) (ha : p A) (hb : p B) :
    X.obj ⟨A,ha⟩ ⟶ X.obj ⟨B,hb⟩ :=
  X.map (homOfLE h)


structure Subdivision (X : Subtype p ⥤ C) : Prop where
  empty : ∀ A, A.val.mask = ∅ → IsZero (X.obj A)
  pullback : ∀ c : BinaryCut ι G, ∀ h : c.Within p,
    IsPullback
      (arrow X c.toLeft h.parent h.left)
      (arrow X c.toRight h.parent h.right)
      (arrow X c.leftMeet h.left h.meet)
      (arrow X c.rightMeet h.right h.meet)

variable (X : Subtype p ⥤ C)

/-- A simultaneous formal-face limit. On each face `s`, this represents
compatible readings on *that* face, or equivalently (when `s` nonempty) on
the collection of all stars containing the face. Both universal properties
are included in the definition; requiring both does not obstruct existence
under the subdivision hypothesis. In particular the empty-face object
is terminal, typically zero. -/
structure FaceLimit where
  diagram : Finset ι ⥤ C
  proj {s} (A) (h : s ⊆ A.val.face) : diagram.obj s ⟶ X.obj A
  map_proj {s t} (le : s ⊆ t) (A) (h : t ⊆ A.val.face) :
    diagram.map (homOfLE le) ≫ proj A h = proj A (le.trans h)
  proj_map {s} {A B} (f : A ⟶ B) (h : s ⊆ A.val.face) :
    proj A h ≫ X.map f = proj B (h.trans (leOfHom f).1)
  hom_ext {s} {T} {f g : T ⟶ diagram.obj s}
    (h : ∀ (A) (e : A.val.face = s), f ≫ proj A e.ge = g ≫ proj A e.ge) : f = g
  liftExists {s} {T} (x : ∀ (A), A.val.face = s → (T ⟶ X.obj A))
    (h : ∀ {A B} (f : A ⟶ B) (ha hb), x A ha ≫ X.map f = x B hb) :
    ∃ l : T ⟶ diagram.obj s, ∀ (A) (ha : A.val.face = s), l ≫ proj A ha.ge = x A ha
  postExists {s : Finset ι} (hs : s.Nonempty) {T}
    (x : ∀ (A), s ⊆ A.val.face → (T ⟶ X.obj A))
    (h : ∀ {A B} (f : A ⟶ B) (ha), x A ha ≫ X.map f =
          x B (ha.trans (leOfHom f).1)) :
    ∃ l : T ⟶ diagram.obj s, ∀ (A ha), l ≫ proj A ha = x A ha

attribute [reassoc (attr := simp)] FaceLimit.map_proj
attribute [reassoc] FaceLimit.proj_map

namespace FaceLimit
variable {X} (F : FaceLimit X)

def lift {s} {T} (x : ∀ (A), A.val.face = s → (T ⟶ X.obj A))
    (h : ∀ {A B} (f : A ⟶ B) (ha hb), x A ha ≫ X.map f = x B hb) :
    T ⟶ F.diagram.obj s :=
  (F.liftExists x h).choose

@[reassoc]
theorem lift_proj {s T} (x : ∀ (A), A.val.face = s → (T ⟶ X.obj A)) (h)
    (A) (ha : A.val.face = s) : F.lift x h ≫ F.proj A ha.ge = x A ha :=
  (F.liftExists x h).choose_spec A ha

variable [HasZeroMorphisms C]

theorem isZero (s) (h : ∀ A : Subtype p, A.val.face ≠ s) : IsZero (F.diagram.obj s) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  exact F.hom_ext (fun A e => (h A e).elim)

theorem empty : IsZero (F.diagram.obj ∅) :=
  F.isZero _ fun A => A.val.nonempty.ne_empty

end FaceLimit

/-- Diagram of readings compatible with face restrictions. -/
structure FaceCone (D : Finset ι ⥤ C) where
  empty : IsZero (D.obj ∅)
  proj {s} (A) (h : s ⊆ A.val.face) : D.obj s ⟶ X.obj A
  map_proj {s t} (le : s ⊆ t) (A) (h : t ⊆ A.val.face) :
    D.map (homOfLE le) ≫ proj A h = proj A (le.trans h)
  proj_map {s} {A B} (f : A ⟶ B) (h : s ⊆ A.val.face) :
    proj A h ≫ X.map f = proj B (h.trans (leOfHom f).1)

namespace FaceLimit
variable {X} (F : FaceLimit X) {D : Finset ι ⥤ C} (c : FaceCone X D)

theorem appExists (s) :
    ∃ f : D.obj s ⟶ F.diagram.obj s, ∀ A h, f ≫ F.proj A h = c.proj A h := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact ⟨c.empty.to_ _, fun _ _ => c.empty.eq_of_src _ _⟩
  · exact F.postExists hs c.proj c.proj_map

/-- Universal map. -/
def liftMap : D ⟶ F.diagram where
  app s := (F.appExists c s).choose
  naturality s t f := by
    refine F.hom_ext ?_
    intro A e
    rw [Category.assoc, Category.assoc, (F.appExists c t).choose_spec A e.ge]
    change D.map (homOfLE (leOfHom f)) ≫ _ =
      _ ≫ F.diagram.map (homOfLE (leOfHom f)) ≫ _
    rw [F.map_proj, c.map_proj, (F.appExists c s).choose_spec]

@[reassoc (attr := simp)]
theorem liftMap_proj (s A h) : (F.liftMap c).app s ≫ F.proj A h = c.proj A h :=
  (F.appExists c s).choose_spec A h

variable [HasZeroMorphisms C] {Y Z : Subtype p ⥤ C}
variable (H : FaceLimit Y) (K : FaceLimit Z)

/-- Map on formal faces. -/
def map (η : X ⟶ Y) : F.diagram ⟶ H.diagram :=
  H.liftMap {
    empty := F.empty
    proj := fun A h => F.proj A h ≫ η.app A
    map_proj := by simp
    proj_map := by
      intro s A B f h
      rw [Category.assoc, ←η.naturality, F.proj_map_assoc]
  }

@[reassoc (attr := simp)]
theorem map_app_proj (η : X ⟶ Y) (s A h) :
    (F.map H η).app s ≫ H.proj A h = F.proj A h ≫ η.app A :=
  H.liftMap_proj _ _ _ _

@[simp]
theorem map_id : F.map F (𝟙 X) = 𝟙 F.diagram := by
  ext s
  exact F.hom_ext fun A e => by simp

theorem map_comp (η : X ⟶ Y) (θ : Y ⟶ Z) :
    F.map K (η ≫ θ) = F.map H η ≫ H.map K θ := by
  ext s
  exact K.hom_ext fun A e => by simp

def mapIso (η : X ≅ Y) : F.diagram ≅ H.diagram where
  hom := F.map H η.hom
  inv := H.map F η.inv
  hom_inv_id := by rw [← map_comp, η.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, η.inv_hom_id, map_id]

end FaceLimit

/-- Admissible meshes. -/
abbrev Tests (p : Aster ι G → Prop) (J : Finset ι) :=
  {M : Mesh J G // M.Within p}

namespace Tests

variable {J K : Finset ι}

def stars (M : Tests p J) : FaceIx J ⥤ Subtype p where
  obj s := ⟨M.val.star s, M.property s⟩
  map f := homOfLE (M.val.mono (leOfHom f))

def starDiagram : Tests p J ⥤ FaceIx J ⥤ Subtype p where
  obj := stars
  map f := { app := fun s => homOfLE (leOfHom f s) }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def diagram (J : Finset ι) : Tests p J ⥤ FaceIx J ⥤ C :=
  starDiagram ⋙ (Functor.whiskeringRight ..).obj X

def res (M : Tests p J) (h : K ⊆ J) : Tests p K :=
  ⟨M.val.res h, fun s => M.property (liftFace h s)⟩

end Tests

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
