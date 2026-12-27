module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Sections over a locus of stars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


omit [Group G] in
section

variable {ℓ ℓ' : ℝ}

/-- A system domain with guaranteed horizon `ℓ`. -/
structure Stage (b : Base ι G) (ℓ : ℝ) (p : Aster ι G → Prop) : Prop where
  pos : 0 < ℓ
  cases : p = b.Valid ∨ ∃ ℓ', ℓ ≤ ℓ' ∧ p = b.Short ℓ'

def Domain (b : Base ι G) (p : Aster ι G → Prop) : Prop := ∃ ℓ, Stage b ℓ p

lemma Stage.domain (h : Stage b ℓ p) : Domain b p := ⟨ℓ,h⟩

lemma Stage.long (b : Base ι G) (h : 0 < ℓ) : Stage b ℓ b.Valid :=
  ⟨h,.inl rfl⟩

lemma Stage.short (b : Base ι G) (h : 0 < ℓ) : Stage b ℓ (b.Short ℓ) :=
  ⟨h,.inr ⟨ℓ,le_rfl,rfl⟩⟩

lemma Domain.long (b : Base ι G) : Domain b b.Valid :=
  (Stage.long b zero_lt_one).domain

lemma Domain.short (b : Base ι G) (h : 0 < ℓ) : Domain b (b.Short ℓ) :=
  (Stage.short b h).domain

lemma Stage.valid (h : Stage b ℓ p) : p ≤ b.Valid := by
  rcases h.cases with rfl | ⟨_,_,rfl⟩
  · exact le_rfl
  · exact fun _ ha => ha.1

lemma Domain.valid (h : Domain b p) : p ≤ b.Valid := by
  obtain ⟨_,h⟩ := h; exact h.valid

lemma Base.short_le (b : Base ι G) (h : ℓ ≤ ℓ') : b.Short ℓ ≤ b.Short ℓ' :=
  fun _ ha => ⟨ha.1, fun i hi => (ha.2 i hi).mono h⟩

lemma Stage.short_le (h : Stage b ℓ p) : b.Short ℓ ≤ p := by
  rcases h.cases with rfl | ⟨_,e,rfl⟩
  · exact fun _ ha => ha.1
  · exact b.short_le e

lemma Stage.lower (h : Stage b ℓ p) (hp : 0 < ℓ') (le : ℓ' ≤ ℓ) : Stage b ℓ' p := by
  refine ⟨hp, ?_⟩
  rcases h.cases with rfl | ⟨_,e,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,le.trans e,rfl⟩

end

/-- Sections over a predicate on admissible stars (i.e., cones). -/
@[ext]
structure Section (X : Subtype p ⥤ C) (r : Subtype p → Prop) (T : C) where
  proj (A : Subtype p) (ha : r A) : T ⟶ X.obj A
  w {A B} (f : A ⟶ B) (ha : r A) (hb : r B) : proj A ha ≫ X.map f = proj B hb

attribute [reassoc] Section.w

def sectionDiagram (X : Subtype p ⥤ C) (r : Subtype p → Prop) : Subtype r ⥤ C :=
  (show Monotone (Subtype.val (p:=r)) from fun _ _ h => h).functor ⋙ X

variable {X : Subtype p ⥤ C} {T U : C}

namespace Section
variable {r s : Subtype p → Prop}

def shrink (x : Section X r T) (h : s ≤ r) : Section X s T where
  proj A ha := x.proj A (h A ha)
  w f _ _ := x.w f ..


def pre (x : Section X r T) (f : U ⟶ T) : Section X r U where
  proj A ha := f ≫ x.proj A ha
  w g a b := by rw [Category.assoc,x.w g a b]

def cone (x : Section X r T) : Cone (sectionDiagram X r) where
  pt := T
  π :=
    { app := fun A => x.proj A.1 A.2
      naturality := by
        intro A B f
        exact (Category.id_comp _).trans (x.w (homOfLE f.le) A.2 B.2).symm }

def ofCone (c : Cone (sectionDiagram X r)) : Section X r c.pt where
  proj A ha := c.π.app ⟨A,ha⟩
  w {A B} f ha hb := c.w (j:=⟨A,ha⟩) (j':=⟨B,hb⟩) (homOfLE f.le)

variable {D : Type u'} [Category.{v'} D]

def post (x : Section X r T) (F : C ⥤ D) : Section (X ⋙ F) r (F.obj T) where
  proj A ha := F.map (x.proj A ha)
  w f ha hb := (F.map_comp _ _).symm.trans (congrArg F.map (x.w f ha hb))

/-- A limiting section. -/
structure Represents (x : Section X r T) : Prop where
  hom_ext {U : C} {f g : U ⟶ T}
    (h : ∀ A ha, f ≫ x.proj A ha = g ≫ x.proj A ha) : f = g
  liftExists {U : C} (y : Section X r U) : ∃ f : U ⟶ T, ∀ A ha, f ≫ x.proj A ha = y.proj A ha

namespace Represents
variable {x : Section X r T}

def lift (h : x.Represents) (y : Section X r U) : U ⟶ T :=
  (h.liftExists y).choose

@[reassoc]
lemma lift_proj (h : x.Represents) (y : Section X r U) (A) (ha) :
    h.lift y ≫ x.proj A ha = y.proj A ha :=
  (h.liftExists y).choose_spec ..

def isLimit (h : x.Represents) : IsLimit x.cone where
  lift c := h.lift (ofCone c)
  fac _ A := h.lift_proj _ A.1 A.2
  uniq c _ k := h.hom_ext (fun A ha => (k ⟨A,ha⟩).trans (h.lift_proj (ofCone c) A ha).symm)

lemma ofIsLimit (h : IsLimit x.cone) : x.Represents where
  hom_ext k := h.hom_ext (fun A => k A.1 A.2)
  liftExists y := ⟨h.lift y.cone, fun A ha => h.fac y.cone ⟨A,ha⟩⟩

lemma post (h : x.Represents) (F : C ⥤ D) [PreservesLimit (sectionDiagram X r) F] :
    (x.post F).Represents :=
  ofIsLimit (isLimitOfPreserves F h.isLimit)

end Represents

end Section

namespace FaceCone

variable {D : Finset ι ⥤ C} (c : FaceCone X D)

def over (s) : Section X (fun A => s ⊆ A.val.face) (D.obj s) where
  proj := c.proj
  w f ha _ := c.proj_map f ha

def here (s) : Section X (fun A => A.val.face = s) (D.obj s) :=
  (c.over s).shrink (fun _ h => h.ge)

def fixed (s) (i) :
    Section X (fun A => A.val.face = s ∧ A.val.root = i) (D.obj s) :=
  (c.here s).shrink (fun _ h => h.1)

/-- A face cone is limiting. -/
structure Complete : Prop where
  here (s) : (c.here s).Represents
  over (s) (hs : s.Nonempty) : (c.over s).Represents

variable {c}

/-- Build a formal-face limit. -/
def Complete.toFaceLimit (h : c.Complete) : FaceLimit X where
  diagram := D
  proj := c.proj
  map_proj := c.map_proj
  proj_map := c.proj_map
  hom_ext {s} := (h.here s).hom_ext
  liftExists {s} _ x k := (h.here s).liftExists ⟨x,k⟩
  postExists {s} hs _ x k := (h.over s hs).liftExists ⟨x,fun f ha _ => k f ha⟩

end FaceCone

namespace FaceLimit

variable [HasZeroMorphisms C] (F : FaceLimit X)

def toFaceCone : FaceCone X F.diagram where
  empty := F.empty
  proj := F.proj
  map_proj := F.map_proj
  proj_map := F.proj_map

lemma complete : F.toFaceCone.Complete where
  here _ :=
    { hom_ext := F.hom_ext
      liftExists := fun x => F.liftExists x.proj x.w }
  over _ hs :=
    { hom_ext := fun k => F.hom_ext (fun A e => k A e.ge)
      liftExists := fun x => F.postExists hs x.proj (fun f ha => x.w f ha _) }

end FaceLimit

section
variable {D : Type u'} [Category.{v'} D]
variable [HasZeroMorphisms C] [HasZeroMorphisms D]

namespace FaceCone

variable {K : Finset ι ⥤ C} (c : FaceCone X K)
variable (E : C ⥤ D) [E.PreservesZeroMorphisms]

def post : FaceCone (X ⋙ E) (K ⋙ E) where
  empty := E.map_isZero c.empty
  proj A ha := E.map (c.proj A ha)
  map_proj le A ha := (E.map_comp ..).symm.trans (congrArg E.map (c.map_proj le A ha))
  proj_map f ha := (E.map_comp ..).symm.trans (congrArg E.map (c.proj_map f ha))

variable {c}

lemma Complete.post [PreservesLimitsOfSize.{0,0} E]
    (h : c.Complete) : (c.post E).Complete where
  here s := (h.here s).post E
  over s hs := (h.over s hs).post E

end FaceCone

def FaceLimit.post (F : FaceLimit X)
    (E : C ⥤ D) [E.PreservesZeroMorphisms] [PreservesLimitsOfSize.{0,0} E] :
    FaceLimit (X ⋙ E) :=
  (F.complete.post E).toFaceLimit

end

namespace Section
variable {Y : Subtype p ⥤ C} {r : Subtype p → Prop}

def map (x : Section X r T) (η : X ⟶ Y) : Section Y r T where
  proj A ha := x.proj A ha ≫ η.app A
  w f ha hb := by rw [Category.assoc, ← η.naturality, x.w_assoc f ha hb]

lemma Represents.transport {x : Section X r T} (h : x.Represents) (e : X ≅ Y) :
    (x.map e.hom).Represents where
  hom_ext k := h.hom_ext fun A ha => by
    rw [← cancel_mono (e.hom.app A), Category.assoc, Category.assoc]
    exact k A ha
  liftExists y := by
    refine ⟨h.lift (y.map e.inv), fun A ha => ?_⟩
    change _ ≫ x.proj A ha ≫ _ = _
    rw [h.lift_proj_assoc]
    change (y.proj A ha ≫ _) ≫ _ = _
    simp

end Section

namespace FaceCone

variable {Y : Subtype p ⥤ C} {K : Finset ι ⥤ C} (c : FaceCone X K)

def map (η : X ⟶ Y) : FaceCone Y K where
  empty := c.empty
  proj A ha := c.proj A ha ≫ η.app A
  map_proj le A ha := by rw [← Category.assoc,c.map_proj]
  proj_map f ha := by rw [Category.assoc, ← η.naturality, ← Category.assoc,c.proj_map]

variable {c}

lemma Complete.transport (h : c.Complete) (e : X ≅ Y) : (c.map e.hom).Complete where
  here s := (h.here s).transport e
  over s hs := (h.over s hs).transport e

end FaceCone

namespace FaceLimit

variable [HasZeroMorphisms C] (F : FaceLimit X)
variable {Y : Subtype p ⥤ C} (H : FaceLimit Y)

def transport (e : X ≅ Y) : FaceLimit Y :=
  (F.complete.transport e).toFaceLimit

lemma map_isIso_face (η : X ⟶ Y) (s)
    (h : ∀ A, A.val.face = s → IsIso (η.app A)) :
    IsIso ((F.map H η).app s) := by
  let x (A) (ha : A.val.face = s) :=
    have := h A ha
    H.proj A ha.ge ≫ inv (η.app A)
  obtain ⟨f,hf⟩ := F.liftExists x (by
    intro A B g ha hb
    have := h A ha
    have := h B hb
    dsimp only [x]
    rw [← cancel_mono (η.app B), Category.assoc, η.naturality,
      Category.assoc, IsIso.inv_hom_id_assoc, H.proj_map, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id])
  refine ⟨f, F.hom_ext ?_, H.hom_ext ?_⟩
  · intro A ha
    have := h A ha
    rw [Category.assoc, hf A ha]
    simp [x]
  · intro A ha
    have := h A ha
    rw [Category.assoc, map_app_proj, ← Category.assoc, hf A ha]
    simp [x]

end FaceLimit

def widen (h : p ≤ q) (A : Subtype p) : Subtype q := ⟨A.val,h _ A.property⟩

def widenFunctor (h : p ≤ q) : Subtype p ⥤ Subtype q :=
  (show Monotone (widen h) from fun _ _ le => le).functor

def FaceCone.reduce {Y : Subtype q ⥤ C} {K : Finset ι ⥤ C}
    (c : FaceCone Y K) (h : p ≤ q) : FaceCone ((restrict h).obj Y) K where
  empty := c.empty
  proj A ha := c.proj (widen h A) ha
  map_proj le A ha := c.map_proj le (widen h A) ha
  proj_map f ha := c.proj_map ((widenFunctor h).map f) ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
