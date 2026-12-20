module

public import OAI.NumberTheory.BSD.C12.BLex.Defs
public import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Integrality for BLex

`F.Hom G` can be described either as maps of `over` or as maps of
`gen` satisfying an integrality condition at each object.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG

variable {S : LexChart} {A : AC} {F G H : BLex S A}

theorem Hom.ext_gen {t t' : F.Hom G} (h : t.gen = t'.gen) : t = t' :=
  Hom.ext_app fun U =>
    AC.Bundle.Hom.ext_fiber (congrArg (·.app U) h)

theorem Iso.ext_gen {e e' : F.Iso G} (h : e.gen = e'.gen) : e = e' :=
  Iso.ext_app fun U =>
    AC.Bundle.Iso.ext_fiber (congrArg (·.app U) h)

def Hom.iso (t : F.Hom G) (h : ∀ U, Function.Bijective (t.over.app U)) : F.Iso G where
  over := t.over.iso h
  gen := t.gen.iso fun U => (t.app U).bijective_fiber (h U)
  comm := t.comm

@[simp] theorem Hom.iso_hom (t : F.Hom G) (h) : (t.iso h).hom = t := rfl
@[simp] theorem Hom.iso_over (t : F.Hom G) (h) :
    (t.iso h).over = t.over.iso h := rfl
@[simp] theorem Hom.iso_gen (t : F.Hom G) (h) :
    (t.iso h).gen = t.gen.iso (fun U => (t.app U).bijective_fiber (h U)) := rfl

section ofApp

def Hom.ofApp (t : ∀ U, F.obj U ⟶ᵦ G.obj U)
    (h : ∀ (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb), t V ∘ᵦ F.map U V f = G.map U V f ∘ᵦ t U) :
    F.Hom G where
  over := {
    app := fun U => (t U).obj
    naturality := fun U V f => congrArg AC.Bundle.Hom.obj (h U V f)
  }
  gen := {
    app := fun U => (t U).fiber
    naturality := fun U V f => congrArg AC.Bundle.Hom.fiber (h U V f)
  }
  comm U := (t U).comm

@[simp] theorem Hom.ofApp_app (t : ∀ U, F.obj U ⟶ᵦ G.obj U) (h) (U : S.Obj) :
    (Hom.ofApp t h).app U = t U := rfl

def Iso.ofApp (e : ∀ U, F.obj U ≅ᵦ G.obj U)
    (h : ∀ (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb),
      (e V).hom ∘ᵦ F.map U V f = G.map U V f ∘ᵦ (e U).hom) :
    F.Iso G :=
  (Hom.ofApp (fun U => (e U).hom) h).iso (fun U => (e U).obj.bijective)

@[simp] theorem Iso.ofApp_app (e : ∀ U, F.obj U ≅ᵦ G.obj U) (h) (U : S.Obj) :
    (Iso.ofApp e h).app U = e U := rfl

end ofApp

section ofOver
variable (F G)

def ofHom (t : F.over.Hom G.over) : F.Hom G :=
  Hom.ofApp (fun U => (F.obj U).ofObj (G.obj U) (t.app U))
    (fun U V f => AC.Bundle.Hom.ext (t.naturality U V f))

def ofIso (e : F.over.Iso G.over) : F.Iso G :=
  (F.ofHom G e.hom).iso (fun U => (e.app U).bijective)

@[simp] theorem ofHom_over (t : F.over.Hom G.over) : (F.ofHom G t).over = t := rfl

theorem ofHom_app (t : F.over.Hom G.over) (U : S.Obj) :
    (F.ofHom G t).app U = (F.obj U).ofObj (G.obj U) (t.app U) := rfl

@[simp] theorem ofIso_over (e : F.over.Iso G.over) : (F.ofIso G e).over = e := rfl

theorem ofIso_app (e : F.over.Iso G.over) (U : S.Obj) :
    (F.ofIso G e).app U = (F.obj U).ofIso (G.obj U) (e.app U) := rfl

variable {F G}

@[simp] theorem Hom.ofHom_over (t : F.Hom G) : F.ofHom G t.over = t := Hom.ext rfl

@[simp] theorem Iso.ofIso_over (e : F.Iso G) : F.ofIso G e.over = e := Iso.ext rfl

end ofOver

/-- Integrality of a natural transformation, i.e. it lifts to
a morphism of arithmetic section functors. -/
def Integral (F G : BLex S A) (t : F.gen.Hom G.gen) : Prop :=
  ∀ U, (F.obj U).Integral (G.obj U) (t.app U)

theorem Hom.integral (t : F.Hom G) : F.Integral G t.gen :=
  fun U => (t.app U).integral

namespace Integral

variable {t : F.gen.Hom G.gen} {s : G.gen.Hom H.gen}

def lift (ht : F.Integral G t) : F.Hom G :=
  Hom.ofApp (fun U => (ht U).lift)
    (fun U V f => AC.Bundle.Hom.ext_fiber (t.naturality U V f))

@[simp] theorem lift_gen (ht : F.Integral G t) : ht.lift.gen = t := rfl

theorem lift_app (ht : F.Integral G t) (U : S.Obj) : ht.lift.app U = (ht U).lift := rfl

theorem id (F : BLex S A) : F.Integral F F.gen.id := F.id.integral

theorem comp (hs : G.Integral H s) (ht : F.Integral G t) : F.Integral H (s.comp t) :=
  (hs.lift.comp ht.lift).integral

theorem zero (F G : BLex S A) : F.Integral G 0 := (0 : F.Hom G).integral

end Integral

theorem integral_iff (t : F.gen.Hom G.gen) :
    F.Integral G t ↔ ∃ u : F.Hom G, u.gen = t := by
  refine ⟨fun h => ⟨h.lift, rfl⟩, ?_⟩
  rintro ⟨u,rfl⟩
  exact u.integral

@[simp] theorem Hom.lift_gen (u : F.Hom G) : u.integral.lift = u := Hom.ext_gen rfl

def Iso.ofIntegral (e : F.gen.Iso G.gen) (h : F.Integral G e.hom)
    (h' : G.Integral F e.symm.hom) : F.Iso G :=
  h.lift.iso fun U =>
    ((F.obj U).ofIntegralIso (G.obj U) (e.app U) (h U) (h' U)).obj.bijective

@[simp] theorem Iso.ofIntegral_gen (e : F.gen.Iso G.gen) (h h') :
    (Iso.ofIntegral (F := F) (G := G) e h h').gen = e := rfl

end OAI.NumberTheory.BSD.BLex
