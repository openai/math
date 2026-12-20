module
public import OAI.NumberTheory.BSD.Cat.Gen.Core
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Natural transformations and isomorphisms of seeds and models
Also basic operations on extensions. Mirrors the API for
`Stage.AddFun` in `OAI.NumberTheory.BSD.Cat.Exact`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

namespace AddFun
variable {C D E : AddSeed}

namespace NatTrans
variable {F G H : AddFun C D}

def id (F : AddFun C D) : F.NatTrans F where
  app X := D.id (F.obj X)
  naturality _ := by simp

def comp (t : G.NatTrans H) (s : F.NatTrans G) : F.NatTrans H where
  app X := t.app X ∘ₚ s.app X
  naturality f := by rw [D.assoc, s.naturality, ← D.assoc, t.naturality, D.assoc]

def whiskerRight (t : F.NatTrans G) (K : AddFun E C) :
    (F.comp K).NatTrans (G.comp K) where
  app X := t.app (K.obj X)
  naturality _ := t.naturality _

def whiskerLeft (K : AddFun D E) (t : F.NatTrans G) :
    (K.comp F).NatTrans (K.comp G) where
  app X := K.map (t.app X)
  naturality {X Y} f := by
    change K.map _ ∘ₚ K.map (F.map f) = K.map (G.map f) ∘ₚ _
    rw [← map_comp,t.naturality,map_comp]

@[simp] theorem id_app (X) : (id F).app X = D.id (F.obj X) := rfl
@[simp] theorem comp_app (t : G.NatTrans H) (s : F.NatTrans G) (X) :
    (t.comp s).app X = t.app X ∘ₚ s.app X := rfl

end NatTrans

namespace NatIso
variable {F G H : AddFun C D}

def hom (e : F.NatIso G) : F.NatTrans G where
  app X := (e.app X).hom
  naturality := e.naturality

def refl (F : AddFun C D) : F.NatIso F where
  app _ := .refl _
  naturality := (NatTrans.id F).naturality

def trans (s : F.NatIso G) (t : G.NatIso H) : F.NatIso H where
  app X := (s.app X).trans (t.app X)
  naturality := (t.hom.comp s.hom).naturality

def symm (e : F.NatIso G) : G.NatIso F where
  app X := (e.app X).symm
  naturality {X Y} f := by
    change (e.app Y).inv ∘ₚ _ = _ ∘ₚ (e.app X).inv
    rw [← D.comp_id (G.map f), ← (e.app X).hom_inv, ← D.assoc (G.map f), ← e.naturality,
      D.assoc, Iso.inv_hom_comp]

def whiskerRight (e : F.NatIso G) (K : AddFun E C) :
    (F.comp K).NatIso (G.comp K) where
  app X := e.app (K.obj X)
  naturality := (e.hom.whiskerRight K).naturality

def whiskerLeft (K : AddFun D E) (e : F.NatIso G) :
    (K.comp F).NatIso (K.comp G) where
  app X := K.mapIso (e.app X)
  naturality := (e.hom.whiskerLeft K).naturality

@[simp] theorem refl_app (X) : (refl F).app X = .refl _ := rfl
@[simp] theorem symm_app (e : F.NatIso G) (X) : e.symm.app X = (e.app X).symm := rfl

@[simp] theorem trans_app (s : F.NatIso G) (t : G.NatIso H) (X) :
    (s.trans t).app X = (s.app X).trans (t.app X) := rfl
@[simp] theorem hom_app (e : F.NatIso G) (X) : e.hom.app X = (e.app X).hom := rfl

end NatIso

end AddFun

namespace Model
open Stage.Obj
variable {B C : AddSeed} {D E : Stage}

namespace NatTrans
variable {F G H : C.Model D}

def id (F : C.Model D) : F.NatTrans F where
  app X := (F.obj X).id
  naturality _ := by simp

def comp (t : G.NatTrans H) (s : F.NatTrans G) : F.NatTrans H where
  app X := t.app X ∘ₒ s.app X
  naturality f := by rw [Hom.assoc, s.naturality, ← Hom.assoc, t.naturality, Hom.assoc]

theorem naturality_apply (t : F.NatTrans G) {X Y} (f : X ⟶ₚ Y) (a) :
    t.app Y (F.map f a) = G.map f (t.app X a) :=
  DFunLike.congr_fun (t.naturality f) a

def whiskerRight (t : F.NatTrans G) (K : B.AddFun C) :
    (F.pre K).NatTrans (G.pre K) where
  app X := t.app (K.obj X)
  naturality _ := t.naturality _

def whiskerLeft (K : Stage.AddFun D E) (t : F.NatTrans G) :
    (F.post K).NatTrans (G.post K) where
  app X := K.map (t.app X)
  naturality {X Y} f := by
    change K.map _ ∘ₒ K.map (F.map f) = K.map (G.map f) ∘ₒ _
    rw [← K.map_comp, t.naturality, K.map_comp]

@[simp] theorem id_app (X) : (id F).app X = (F.obj X).id := rfl
@[simp] theorem comp_app (t : G.NatTrans H) (s : F.NatTrans G) (X) :
    (t.comp s).app X = t.app X ∘ₒ s.app X := rfl

end NatTrans

namespace NatIso
variable {F G H : C.Model D}

def hom (e : F.NatIso G) : F.NatTrans G where
  app X := (e.app X).hom
  naturality := e.naturality

theorem naturality_apply (t : F.NatIso G) {X Y} (f : X ⟶ₚ Y) (a) :
    t.app Y (F.map f a) = G.map f (t.app X a) :=
  t.hom.naturality_apply f a

def refl (F : C.Model D) : F.NatIso F where
  app _ := .refl _
  naturality := (NatTrans.id F).naturality

def trans (s : F.NatIso G) (t : G.NatIso H) : F.NatIso H where
  app X := (s.app X).trans (t.app X)
  naturality := (t.hom.comp s.hom).naturality

def symm (e : F.NatIso G) : G.NatIso F where
  app X := (e.app X).symm
  naturality {X Y} f := by
    ext a
    apply (e.app Y).injective
    simp [e.naturality_apply]

def whiskerRight (e : F.NatIso G) (K : B.AddFun C) :
    (F.pre K).NatIso (G.pre K) where
  app X := e.app (K.obj X)
  naturality := (e.hom.whiskerRight K).naturality

def whiskerLeft (K : Stage.AddFun D E) (e : F.NatIso G) :
    (F.post K).NatIso (G.post K) where
  app X := K.mapIso (e.app X)
  naturality := (e.hom.whiskerLeft K).naturality

@[simp] theorem refl_app (X) : (refl F).app X = .refl _ := rfl
@[simp] theorem symm_app (e : F.NatIso G) (X) : e.symm.app X = (e.app X).symm := rfl

@[simp] theorem trans_app (s : F.NatIso G) (t : G.NatIso H) (X) :
    (s.trans t).app X = (s.app X).trans (t.app X) := rfl
@[simp] theorem hom_app (e : F.NatIso G) (X) : e.hom.app X = (e.app X).hom := rfl

end NatIso

end Model

end OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {S : AddSeed} {C D : Stage} {F G : AddFun C D}

def NatTrans.restrictModel (t : F.NatTrans G) (M : S.Model C) :
    (M.post F).NatTrans (M.post G) where
  app X := t.app (M.obj X)
  naturality f := t.naturality (M.map f)

def NatIso.restrictModel (t : F.NatIso G) (M : S.Model C) :
    (M.post F).NatIso (M.post G) where
  app X := t.app (M.obj X)
  naturality f := t.naturality (M.map f)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.AddFun

variable {S T : AddSeed} {F G : S.AddFun T} {C : Stage}

def NatTrans.applyModel (t : F.NatTrans G) (M : T.Model C) :
    (M.pre F).NatTrans (M.pre G) where
  app X := M.map (t.app X)
  naturality f := by
    change M.map _ ∘ₒ M.map (F.map f) = M.map (G.map f) ∘ₒ _
    rw [← M.map_comp, t.naturality, M.map_comp]

def NatIso.applyModel (t : F.NatIso G) (M : T.Model C) :
    (M.pre F).NatIso (M.pre G) where
  app X := M.mapIso (t.app X)
  naturality := (t.hom.applyModel M).naturality

end OAI.NumberTheory.ShaFiniteness.AddSeed.AddFun

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model.Extension
variable {S : AddSeed} {C D E : Stage}
variable {M : S.Model C} {N : S.Model D} {P : S.Model E}

def natIso (T : M.Extension N) : (M.post T.F).NatIso N where
  app X := (T.link X).iso
  naturality f := (Stage.AddFun.Link.relHom_iff _ _).mp (T.rel f)

@[implicit_reducible] def ofIso {F : Stage.AddFun C D} (t : (M.post F).NatIso N) :
    M.Extension N where
  F := F
  link X := ⟨t.app X⟩
  rel f := (Stage.AddFun.Link.relHom_iff _ _).mpr (t.naturality f)

@[implicit_reducible] def root (M : S.Model C) (F : Stage.AddFun C D) :
    M.Extension (M.post F) :=
  ofIso (F := F) (.refl _)

@[implicit_reducible] def id (M : S.Model C) : M.Extension M :=
  root M (.id C)

@[implicit_reducible] def comp (T : N.Extension P) (R : M.Extension N) : M.Extension P :=
  ofIso (F := T.F.comp R.F) ((R.natIso.whiskerLeft T.F).trans T.natIso)

@[implicit_reducible] def pull (T : M.Extension N) {F : Stage.AddFun C D} (e : F.NatIso T.F) :
    M.Extension N :=
  ofIso ((e.restrictModel M).trans T.natIso)

theorem root_link (F : Stage.AddFun C D) (X : S.Obj) :
    (root M F).link X = F.root (M.obj X) := rfl

theorem id_link (X : S.Obj) :
    (id M).link X = Stage.AddFun.Link.id (M.obj X) := rfl

theorem comp_link (T : N.Extension P) (R : M.Extension N) (X : S.Obj) :
    (T.comp R).link X = (T.link X).comp (R.link X) := rfl

theorem pull_link (T : M.Extension N) {F : Stage.AddFun C D} (e : F.NatIso T.F) (X : S.Obj) :
    (T.pull e).link X = (T.link X).pull e := rfl

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model.Extension
