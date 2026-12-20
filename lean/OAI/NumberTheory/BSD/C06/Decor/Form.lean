module

public import OAI.NumberTheory.BSD.C06.Lex.Basic
public import OAI.NumberTheory.BSD.C12.BLex.Integral
public import OAI.NumberTheory.BSD.C06.Decor.Strict
public import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD
open AG

variable {S : LexChart} {A : AC} {F G : LexMod S A.G}

namespace BLex

/-- A left exact arithmetic lift of a section functor, up to
isomorphism over the identity generic transformation. -/
structure Form (A : AC) (F : LexMod S A.G) where
  obj (U : S.Obj) : A.Form (F.obj U)
  map_integral (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (obj U).Integral (obj V) (F.map U V f)
  map_embeds (U V : S.Obj) {W : VB S.X} {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W} :
    VB.SES f g → (obj U).Embeds (obj V) (F.map U V f)

namespace Form

variable (m : Form A F)

@[ext] theorem ext {m n : Form A F} (h : ∀ U, m.obj U = n.obj U) : m = n := by
  cases m; cases n; cases funext h; rfl

abbrev «on» (V : VB S.X) : A.Form (F.on V) := m.obj (.ofVB V)
abbrev sec (L : Line S.X) : A.Form (F.sec L) := m.on L.vb
abbrev base : A.Form F.base := m.sec 0

def map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (m.obj U).bundle ⟶ᵦ (m.obj V).bundle :=
  (m.map_integral U V f).lift

@[simp] theorem map_fiber (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (m.map U V f).fiber = F.map U V f := rfl

@[simp] theorem map_id (U : S.Obj) :
    m.map U U U.vb.id = (m.obj U).bundle.id :=
  AC.Bundle.Hom.ext_fiber (F.map_id U)

theorem map_comp (U V W : S.Obj) (g : V.vb ⟶ᵥ W.vb) (f : U.vb ⟶ᵥ V.vb) :
    m.map U W (g.comp f) = m.map V W g ∘ᵦ m.map U V f :=
  AC.Bundle.Hom.ext_fiber (F.map_comp U V W g f)

@[simp] theorem map_add (U V : S.Obj) (f g : U.vb ⟶ᵥ V.vb) :
    m.map U V (f + g) = m.map U V f + m.map U V g :=
  AC.Bundle.Hom.ext_fiber (F.map_add U V f g)

/-- Arithmetic realization with prescribed generic fiber. -/
@[implicit_reducible] def toBLex : BLex S A where
  over := {
    obj U := (m.obj U).obj
    map U V f := (m.map U V f).obj
    map_id U := congrArg AC.Bundle.Hom.obj (m.map_id U)
    map_comp U V W g f := congrArg AC.Bundle.Hom.obj (m.map_comp U V W g f)
    map_add U V f g := congrArg AC.Bundle.Hom.obj (m.map_add U V f g)
    map_ses U V W f _ h :=
      ((m.map U V f).lexact_iff _).mpr
        ⟨(m.map_embeds U V h).strict.lift, F.map_ses U V W h⟩
  }
  gen := F
  link := {
    app U := (m.obj U).link.iso
    naturality U V f := (AddFun.Link.relHom_iff ..).mp (m.map U V f).comm
  }
  free U := (m.obj U).free

@[acproj] theorem toBLex_gen : m.toBLex.gen = F := rfl

theorem toBLex_obj (U : S.Obj) :
    m.toBLex.obj U = (m.obj U).bundle := rfl

theorem toBLex_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    m.toBLex.map U V f = m.map U V f := rfl

abbrev Acyclic (V : VB S.X) : Prop := m.toBLex.Acyclic V
abbrev Exact : Prop := m.toBLex.Exact

def Integral (n : Form A G) (t : F.Hom G) : Prop :=
  ∀ U, (m.obj U).Integral (n.obj U) (t.app U)

end Form

/-- The form associated to an arithmetic module. -/
@[implicit_reducible] def form (B : BLex S A) : Form A B.gen where
  obj U := (B.obj U).form
  map_integral U V f := (B.map U V f).formIntegral
  map_embeds U V W f g h :=
    let i := B.map U V f
    let p := B.map V (.ofVB W) g
    let hp := (i.lexact_iff p).mp (B.over.map_ses U V (.ofVB W) h)
    ⟨i.form_strict_iff.mpr hp.1, hp.2.injective⟩

@[simp] theorem form_obj (B : BLex S A) (U : S.Obj) :
    B.form.obj U = (B.obj U).form := rfl

@[simp] theorem Form.toBLex_form (m : Form A F) : m.toBLex.form = m :=
  Form.ext fun U => (m.obj U).bundle_form

end BLex

namespace AC.Decor

variable {D E : A.Decor}

/-- An everywhere-defined decoration with exact underlying form. -/
structure Lift (D : A.Decor) (F : LexMod S A.G) where
  obj (U : S.Obj) : D.Mark (F.obj U)
  map_allows (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (obj U).Allows (obj V) (F.map U V f)
  -- Restated so that we can define `form` without a lawfulness hypothesis.
  map_integral (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (obj U).form.Integral (obj V).form (F.map U V f)
  map_embeds (U V : S.Obj) {W : VB S.X} {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W} :
    VB.SES f g → (obj U).form.Embeds (obj V).form (F.map U V f)
  map_projects (V W : S.Obj) {U : VB S.X} {f : U ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} :
    VB.SES f g → (obj V).form.Projects (obj W).form (F.map V W g)

namespace Lift

variable (d : D.Lift F)

@[ext] theorem ext {d e : D.Lift F} (h : ∀ U, d.obj U = e.obj U) : d = e := by
  cases d; cases e; cases funext h; rfl

abbrev «on» (V : VB S.X) : D.Mark (F.on V) := d.obj (.ofVB V)
abbrev sec (L : Line S.X) : D.Mark (F.sec L) := d.on L.vb
abbrev base : D.Mark F.base := d.sec 0

def Allows (e : D.Lift G) (t : F.Hom G) : Prop :=
  ∀ U, (d.obj U).Allows (e.obj U) (t.app U)

@[implicit_reducible] def form : BLex.Form A F where
  obj U := (d.obj U).form
  map_integral := d.map_integral
  map_embeds := d.map_embeds

@[simp] theorem form_obj (U : S.Obj) : d.form.obj U = (d.obj U).form := rfl

theorem exact_form : d.form.Exact :=
  fun _ => LexMod.acyclic_of_surj fun V W _ _ s =>
    (d.map_projects (.ofVB V) (.ofVB W) s).surjective_lift

include d in
protected theorem exact : F.Exact :=
  fun _ => LexMod.acyclic_of_surj fun V W _ _ s =>
    (d.map_projects (.ofVB V) (.ofVB W) s).surjective

def push (p : D.Push E) [E.Lawful] [p.Lawful] : E.Lift F where
  obj U := p.map (d.obj U)
  map_allows U V f := p.allows (d.map_allows U V f)
  map_integral U V f := (p.allows (d.map_allows U V f)).integral
  map_embeds U V _ f _ h :=
    p.embeds (d.map_allows U V f) (d.map_embeds U V h)
  map_projects V W _ _ g h :=
    p.projects (d.map_allows V W g) (d.map_projects V W h)

@[simp] theorem push_obj (p : D.Push E) [E.Lawful] [p.Lawful] (U : S.Obj) :
    (d.push p).obj U = p.map (d.obj U) := rfl

end Lift

/-- Decoration on the acyclic locus of the given form. -/
structure Coat (D : A.Decor) (m : BLex.Form A F) where
  obj (U : S.Obj) (h : m.Acyclic U.vb) : D.Mark (F.obj U)
  form_obj (U : S.Obj) (h : m.Acyclic U.vb) : (obj U h).form = m.obj U
  map_allows (U V : S.Obj) (hU : m.Acyclic U.vb) (hV : m.Acyclic V.vb) (f : U.vb ⟶ᵥ V.vb) :
    (obj U hU).Allows (obj V hV) (F.map U V f)

attribute [simp] Coat.form_obj

namespace Coat

variable {m : BLex.Form A F}

@[ext] theorem ext {c c' : D.Coat m}
    (h : ∀ U h, c.obj U h = c'.obj U h) : c = c' := by
  cases c; cases c'
  cases funext fun U => funext (h U); rfl

variable (c : D.Coat m)

abbrev «on» (V : VB S.X) (h : m.Acyclic V) : D.Mark (F.on V) :=
  c.obj (.ofVB V) h
abbrev sec (L : Line S.X) (h : m.Acyclic L.vb) : D.Mark (F.sec L) := c.on L.vb h
abbrev base (h : m.Acyclic (0 : Line S.X).vb) : D.Mark F.base := c.sec 0 h

end Coat

def Lift.coat (d : D.Lift F) : D.Coat d.form where
  obj U _ := d.obj U
  form_obj _ _ := rfl
  map_allows U V _ _ := d.map_allows U V

@[simp] theorem Lift.coat_obj (d : D.Lift F) (U : S.Obj) (h) :
    d.coat.obj U h = d.obj U := rfl

end AC.Decor

/-! ## Order and arithmetic -/

namespace BLex.Form

variable {H : LexMod S A.G} {m : Form A F} {n : Form A G}

instance : PartialOrder (Form A F) := PartialOrder.lift obj fun _ _ e => ext (congrFun e)

theorem le_def (m m' : Form A F) : m ≤ m' ↔ ∀ U, m.obj U ≤ m'.obj U := Iff.rfl

theorem integral_id_iff (m m' : Form A F) : m.Integral m' F.id ↔ m ≤ m' := Iff.rfl

namespace Integral

theorem app {t : F.Hom G} (h : m.Integral n t) (U : S.Obj) :
    (m.obj U).Integral (n.obj U) (t.app U) := h U

theorem id (m : Form A F) : m.Integral m F.id := le_rfl (α := Form A F)

theorem comp {p : Form A H} {t : G.Hom H} {s : F.Hom G}
    (ht : n.Integral p t) (hs : m.Integral n s) : m.Integral p (t.comp s) :=
  fun U => (ht U).comp (hs U)

theorem mono {m' : Form A F} {n' : Form A G} {t : F.Hom G}
    (h : m.Integral n t) (hm : m' ≤ m) (hn : n ≤ n') : m'.Integral n' t :=
  fun U => (h U).mono (hm U) (hn U)

theorem zero (m : Form A F) (n : Form A G) : m.Integral n 0 :=
  fun _ => .zero _ _

variable {t t' : F.Hom G}

theorem add (h : m.Integral n t) (h' : m.Integral n t') : m.Integral n (t+t') :=
  fun U => (h U).add (h' U)

theorem neg (h : m.Integral n t) : m.Integral n (-t) :=
  fun U => (h U).neg

theorem sub (h : m.Integral n t) (h' : m.Integral n t') : m.Integral n (t-t') :=
  fun U => (h U).sub (h' U)

end Integral
end BLex.Form

namespace AC.Decor.Lift

variable {D : A.Decor} [D.Lawful] {H : LexMod S A.G} {m : D.Lift F} {n : D.Lift G}

instance : PartialOrder (D.Lift F) := PartialOrder.lift obj fun _ _ e => ext (congrFun e)

theorem le_def (m m' : D.Lift F) : m ≤ m' ↔ ∀ U, m.obj U ≤ m'.obj U := Iff.rfl

theorem allows_id_iff (m m' : D.Lift F) : m.Allows m' F.id ↔ m ≤ m' := Iff.rfl

namespace Allows

omit [D.Lawful] in
theorem app {t : F.Hom G} (h : m.Allows n t) (U : S.Obj) :
    (m.obj U).Allows (n.obj U) (t.app U) := h U

theorem id (m : D.Lift F) : m.Allows m F.id := le_rfl (α := D.Lift F)

theorem comp {p : D.Lift H} {t : G.Hom H} {s : F.Hom G}
    (ht : n.Allows p t) (hs : m.Allows n s) : m.Allows p (t.comp s) :=
  fun U => (ht U).comp (hs U)

theorem mono {m' : D.Lift F} {n' : D.Lift G} {t : F.Hom G}
    (h : m.Allows n t) (hm : m' ≤ m) (hn : n ≤ n') : m'.Allows n' t :=
  fun U => (h U).mono (hm U) (hn U)

theorem zero (m : D.Lift F) (n : D.Lift G) : m.Allows n 0 :=
  fun _ => .zero _ _

variable {t t' : F.Hom G}

theorem add (h : m.Allows n t) (h' : m.Allows n t') : m.Allows n (t+t') :=
  fun U => (h U).add (h' U)

theorem neg (h : m.Allows n t) : m.Allows n (-t) :=
  fun U => (h U).neg

theorem sub (h : m.Allows n t) (h' : m.Allows n t') : m.Allows n (t-t') :=
  fun U => (h U).sub (h' U)

end Allows

theorem Allows.integral {t : F.Hom G} (h : m.Allows n t) :
    m.form.Integral n.form t := fun U => (h U).integral

theorem form_mono : Monotone (form : D.Lift F → BLex.Form A F) :=
  fun _ _ h U => Mark.form_mono (h U)

end AC.Decor.Lift

/-! ## Comparison with bundled arithmetic modules -/

namespace BLex

namespace Form

theorem integral_iff (m : Form A F) (n : Form A G) (t : F.Hom G) :
    m.Integral n t ↔ m.toBLex.Integral n.toBLex t :=
  Iff.rfl

namespace Integral

variable {m : Form A F} {n : Form A G} {t : F.Hom G}

/-- Lift an integral transformation to the associated arithmetic modules. -/
def lift (h : m.Integral n t) : m.toBLex.Hom n.toBLex :=
  ((m.integral_iff ..).mp h).lift

@[simp] theorem lift_gen (h : m.Integral n t) : h.lift.gen = t := rfl

theorem lift_app (h : m.Integral n t) (U : S.Obj) :
    h.lift.app U = (h U).lift := rfl

end Integral

theorem Acyclic.map_projects {m : Form A F} {U : VB S.X} (h : m.Acyclic U) (V W : S.Obj)
    {f : U ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (s : VB.SES f g) :
    (m.obj V).Projects (m.obj W) (F.map V W g) :=
  (AC.Form.projects_iff (m.map V W g)).mpr
    (LexMod.Acyclic.map_ses (.ofVB U) V W h s).surjective

theorem Exact.acyclic {m : Form A F} (h : m.Exact) (V : VB S.X) : m.Acyclic V := h V

theorem Exact.map_projects {m : Form A F} (h : m.Exact) (V W : S.Obj) {U : VB S.X}
    {f : U ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (s : VB.SES f g) :
    (m.obj V).Projects (m.obj W) (F.map V W g) :=
  (h.acyclic U).map_projects V W s

theorem Acyclic.gen {m : Form A F} {U : VB S.X} (h : m.Acyclic U) : F.Acyclic U :=
  LexMod.acyclic_of_surj fun V W _ _ s =>
    (h.map_projects (.ofVB V) (.ofVB W) s).surjective

theorem Exact.gen {m : Form A F} (h : m.Exact) : F.Exact :=
  fun V => (h.acyclic V).gen

end Form

variable (B : BLex S A)

@[simp] theorem form_integral (C : BLex S A) (t : B.gen.Hom C.gen) :
    B.form.Integral C.form t ↔ B.Integral C t :=
  forall_congr' (fun U => (B.obj U).form_integral ..)

/-- Isomorphism back and forth over identity of the generic module. -/
def formIso : B.Iso B.form.toBLex :=
  .ofIntegral (.refl _)
    (fun U => (B.obj U).integral_form_bundle)
    (by
      intro U
      rw [LexMod.Iso.hom_app, LexMod.Iso.symm_app, LexMod.Iso.refl_app, Obj.Iso.symm_refl]
      exact (B.obj U).integral_form_bundle')

@[simp] theorem formIso_gen : B.formIso.gen = .refl B.gen := rfl

@[simp] theorem form_acyclic (V : VB S.X) : B.form.Acyclic V ↔ B.Acyclic V :=
  B.formIso.over.acyclic_iff.symm

@[simp] theorem form_exact : B.form.Exact ↔ B.Exact :=
  B.formIso.over.exact_iff.symm

end BLex

namespace AC.Decor

variable {D E : A.Decor}

namespace Coat

variable {m : BLex.Form A F}

/-- Decorate everywhere if exact. -/
def lift (c : D.Coat m) (h : m.Exact) : D.Lift F where
  obj U := c.obj U (h _)
  map_allows U V := c.map_allows U V _ _
  map_integral U V f := by simpa using m.map_integral U V f
  map_embeds U V _ _ _ s := by simpa using m.map_embeds U V s
  map_projects V W _ _ _ s := by simpa using h.map_projects V W s

@[simp] theorem lift_obj (c : D.Coat m) (h : m.Exact) (U : S.Obj) :
    (c.lift h).obj U = c.obj U (h _) := rfl

@[simp] theorem form_lift (c : D.Coat m) (h : m.Exact) : (c.lift h).form = m :=
  BLex.Form.ext fun U => c.form_obj U (h _)

end Coat

theorem Lift.Allows.push {d : D.Lift F} {e : D.Lift G} {t : F.Hom G}
    (h : d.Allows e t) (p : D.Push E) [E.Lawful] [p.Lawful] :
    (d.push p).Allows (e.push p) t :=
  fun U => p.allows (h U)

end AC.Decor

end OAI.NumberTheory.BSD
