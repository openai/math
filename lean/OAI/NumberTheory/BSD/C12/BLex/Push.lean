module

public import OAI.NumberTheory.BSD.C12.BLex.Pre
public import OAI.NumberTheory.BSD.C03.Strong.Map
public import OAI.NumberTheory.BSD.C06.Lex.Push

/-!
# Links for arithmetic maps

Mirrors the `LexMod.Link` API for bundle-valued functors, strict projections
on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG

variable {A B C : AC} {S T : LexChart}

@[implicit_reducible] def push (F : BLex S A) (p : AC.Map A B) : BLex S B where
  over := F.over.push p.C
  gen := F.gen.push p.G
  link :=
    ⟨fun U => (p.bundle (F.obj U)).link.iso, ((F.over.pushIso p.sq.toNatIso).trans (F.link.push p.G)).naturality⟩
  free U := (p.bundle (F.obj U)).free

@[acproj] theorem push_over (F : BLex S A) (p : AC.Map A B) : (F.push p).over = F.over.push p.C := rfl
@[acproj] theorem push_gen (F : BLex S A) (p : AC.Map A B) : (F.push p).gen = F.gen.push p.G := rfl
theorem push_link (F : BLex S A) (p : AC.Map A B) :
    (F.push p).link = (F.over.pushIso p.sq.toNatIso).trans (F.link.push p.G) := rfl
theorem push_obj (F : BLex S A) (p : AC.Map A B) (U : S.Obj) :
    (F.push p).obj U = p.bundle (F.obj U) := rfl

structure Link (p : AC.Map A B) (F : BLex S A) (F' : BLex S B) where
  over : LexMod.Link p.C F.over F'.over
  gen : LexMod.Link p.G F.gen F'.gen
  comm : p.sq.LexCompat F.link F'.link over gen

def rootLink (F : BLex S A) (p : AC.Map A B) : Link p F (F.push p) where
  over := F.over.rootLink p.C
  gen := F.gen.rootLink p.G
  comm := fun U => (p.root (F.obj U)).comm

@[simp] theorem rootLink_over (F : BLex S A) (p : AC.Map A B) :
    (F.rootLink p).over = F.over.rootLink p.C := rfl
@[simp] theorem rootLink_gen (F : BLex S A) (p : AC.Map A B) :
    (F.rootLink p).gen = F.gen.rootLink p.G := rfl

variable {p : AC.Map A B} {q : AC.Map B C} {F G H : BLex S A}
  {F' G' H' : BLex S B} {F'' G'' : BLex S C}

namespace Link
variable (l : Link p F F') (m : Link p G G') (n : Link p H H')

def link (U : S.Obj) : p.Link (F.obj U) (F'.obj U) where
  obj := l.over.link U
  fiber := l.gen.link U
  comm := l.comm U

@[simp] theorem link_obj (U : S.Obj) : (l.link U).obj = l.over.link U := rfl
@[simp] theorem link_fiber (U : S.Obj) : (l.link U).fiber = l.gen.link U := rfl

abbrev «on» (V : VB S.X) := l.link (.ofVB V)
abbrev base : p.Link F.base F'.base := l.on _

@[ext] theorem ext {l m : Link p F F'} (h : l.over = m.over) : l = m := by
  have h' : l.gen = m.gen := by
    refine LexMod.Link.ext_link fun U => ?_
    exact congrArg AC.Map.Link.fiber (show l.link U = m.link U from
      AC.Map.Link.ext (congrArg (·.link U) h))
  cases l; cases m; cases h; cases h'; rfl

theorem ext_link {l m : Link p F F'} (h : ∀ U, l.link U = m.link U) : l = m :=
  ext (LexMod.Link.ext_link fun U => congrArg AC.Map.Link.obj (h U))

def iso : (F.push p).Iso F' where
  over := l.over
  gen := l.gen
  comm U := ((l.link U).iso).comm

@[simp] theorem iso_over : l.iso.over = l.over := rfl
@[simp] theorem iso_gen : l.iso.gen = l.gen := rfl
@[simp] theorem iso_app (U : S.Obj) : l.iso.app U = (l.link U).iso := rfl

def map (f : F.Hom G) : F'.Hom G' where
  over := l.over.map m.over f.over
  gen := l.gen.map m.gen f.gen
  comm U := ((l.link U).map (m.link U) (f.app U)).comm

@[simp] theorem map_over (f : F.Hom G) : (l.map m f).over = l.over.map m.over f.over := rfl
@[simp] theorem map_gen (f : F.Hom G) : (l.map m f).gen = l.gen.map m.gen f.gen := rfl
@[simp] theorem map_app (f : F.Hom G) (U : S.Obj) :
    (l.map m f).app U = (l.link U).map (m.link U) (f.app U) := rfl

def mapIso (e : F.Iso G) : F'.Iso G' where
  over := l.over.mapIso m.over e.over
  gen := l.gen.mapIso m.gen e.gen
  comm U := ((l.link U).mapIso (m.link U) (e.app U)).comm

@[simp] theorem mapIso_over (e : F.Iso G) : (l.mapIso m e).over = l.over.mapIso m.over e.over := rfl
@[simp] theorem mapIso_gen (e : F.Iso G) : (l.mapIso m e).gen = l.gen.mapIso m.gen e.gen := rfl
@[simp] theorem mapIso_app (e : F.Iso G) (U : S.Obj) :
    (l.mapIso m e).app U = (l.link U).mapIso (m.link U) (e.app U) := rfl

def change (m : Link p F G') : F'.Iso G' where
  over := l.over.change m.over
  gen := l.gen.change m.gen
  comm U := ((l.link U).change (m.link U)).comm

@[simp] theorem change_over (m : Link p F G') : (l.change m).over = l.over.change m.over := rfl
@[simp] theorem change_gen (m : Link p F G') : (l.change m).gen = l.gen.change m.gen := rfl
@[simp] theorem change_app (m : Link p F G') (U : S.Obj) :
    (l.change m).app U = (l.link U).change (m.link U) := rfl

def pre (a : LexChart.Pre T S) : Link p (F.pre a) (F'.pre a) where
  over := l.over.pre a
  gen := l.gen.pre a
  comm := l.comm.pre a

@[simp] theorem pre_over (a : LexChart.Pre T S) : (l.pre a).over = l.over.pre a := rfl
@[simp] theorem pre_gen (a : LexChart.Pre T S) : (l.pre a).gen = l.gen.pre a := rfl

@[simp] theorem pre_link (a : LexChart.Pre T S) (U : T.Obj) :
    (l.pre a).link U = l.link (a.obj U) := rfl

def id (F : BLex S A) : Link (.id A) F F where
  over := LexMod.Link.id F.over
  gen := LexMod.Link.id F.gen
  comm := fun U => (AC.Map.Link.id (F.obj U)).comm

@[simp] theorem id_over (F : BLex S A) : (id F).over = LexMod.Link.id F.over := rfl
@[simp] theorem id_gen (F : BLex S A) : (id F).gen = LexMod.Link.id F.gen := rfl

@[simp] theorem id_link (F : BLex S A) (U) : (id F).link U = .id _ := rfl

def comp (r : Link q F' F'') (l : Link p F F') : Link (q.comp p) F F'' where
  over := r.over.comp l.over
  gen := r.gen.comp l.gen
  comm := fun U => ((r.link U).comp (l.link U)).comm

@[simp] theorem comp_over (r : Link q F' F'') (l : Link p F F') :
    (r.comp l).over = r.over.comp l.over := rfl
@[simp] theorem comp_gen (r : Link q F' F'') (l : Link p F F') :
    (r.comp l).gen = r.gen.comp l.gen := rfl

@[simp] theorem comp_link (r : Link q F' F'') (l : Link p F F') (U) :
    (r.comp l).link U = (r.link U).comp (l.link U) := rfl

def relink (e : F'.Iso G') : Link p F G' where
  over := l.over.trans e.over
  gen := l.gen.trans e.gen
  comm := fun U => ((l.link U).relink (e.app U)).comm

@[simp] theorem relink_over (e : F'.Iso G') : (l.relink e).over = l.over.trans e.over := rfl
@[simp] theorem relink_gen (e : F'.Iso G') : (l.relink e).gen = l.gen.trans e.gen := rfl

@[simp] theorem relink_link (e : F'.Iso G') (U) :
    (l.relink e).link U = (l.link U).relink (e.app U) := rfl

def ofOver (F : BLex S A) (F' : BLex S B) (p : AC.Map A B)
    (k : LexMod.Link p.C F.over F'.over) : Link p F F' where
  over := k
  gen := p.sq.lexBottom F.link F'.link k
  comm := p.sq.lexCompat_bottom F.link F'.link k

@[simp] theorem ofOver_over (F : BLex S A) (F' : BLex S B) (p : AC.Map A B)
    (k : LexMod.Link p.C F.over F'.over) : (ofOver F F' p k).over = k := rfl
@[simp] theorem ofOver_gen (F : BLex S A) (F' : BLex S B) (p : AC.Map A B)
    (k : LexMod.Link p.C F.over F'.over) :
    (ofOver F F' p k).gen = p.sq.lexBottom F.link F'.link k := rfl

include l in
theorem acyclic_of {V} (h : F.Acyclic V) : F'.Acyclic V :=
  l.over.acyclic_of h.over

include l in
theorem exact_of (h : F.Exact) : F'.Exact := fun V => l.acyclic_of (h V)

theorem rel_mapObj (U V : S.Obj) (a : U.vb ⟶ᵥ V.vb) :
    (l.link U).relHom (l.link V) (F.map U V a) (F'.map U V a) :=
  l.over.rel_mapObj U V a

theorem rel_mapIsoObj (U V : S.Obj) (a : U.vb ≃ᵥ V.vb) :
    (l.link U).relIso (l.link V) (F.mapIso U V a) (F'.mapIso U V a) :=
  l.over.rel_mapIsoObj U V a

theorem rel_hom {U V : VB S.X} (a : U ⟶ᵥ V) :
    (l.on U).relHom (l.on V) (F.hom a) (F'.hom a) :=
  l.over.rel_hom a

theorem rel_homIso {U V : VB S.X} (a : U ≃ᵥ V) :
    (l.on U).relIso (l.on V) (F.homIso a) (F'.homIso a) :=
  l.over.rel_homIso a

def relHom (f : F.Hom G) (f' : F'.Hom G') := l.over.relHom m.over f.over f'.over
def relIso (e : F.Iso G) (e' : F'.Iso G') := l.over.relIso m.over e.over e'.over

theorem rel_map (f : F.Hom G) : l.relHom m f (l.map m f) := l.over.rel_map m.over f.over
theorem rel_mapIso (e : F.Iso G) : l.relIso m e (l.mapIso m e) :=
  l.over.rel_mapIso m.over e.over
theorem rel_change (m : Link p F G') : l.relIso m (.refl F) (l.change m) :=
  l.over.rel_change m.over

theorem rel_id : l.relHom l F.id F'.id := l.over.rel_id
theorem rel_refl : l.relIso l (.refl F) (.refl F') := l.rel_id
theorem rel_zero : l.relHom m 0 0 := l.over.rel_zero m.over

namespace relHom

variable {l m n} {f : F.Hom G} {f' : F'.Hom G'}

theorem over (h : l.relHom m f f') : l.over.relHom m.over f.over f'.over := h

theorem eq (h : l.relHom m f f') : l.map m f = f' := Hom.ext h.over.eq

theorem gen (h : l.relHom m f f') : l.gen.relHom m.gen f.gen f'.gen := by
  rw [← h.eq]
  exact l.gen.rel_map m.gen f.gen

theorem app (h : l.relHom m f f') (U) :
    (l.link U).relHom (m.link U) (f.app U) (f'.app U) := h.over.app U

theorem comp {g g'} (k : m.relHom n g g') (h : l.relHom m f f') :
    l.relHom n (g.comp f) (g'.comp f') :=
  k.over.comp h.over

theorem add (h : l.relHom m f f') {g g'} (k : l.relHom m g g') :
    l.relHom m (f + g) (f' + g') :=
  h.over.add k.over

theorem neg (h : l.relHom m f f') : l.relHom m (-f) (-f') := h.over.neg

theorem sub (h : l.relHom m f f') {g g'} (k : l.relHom m g g') :
    l.relHom m (f - g) (f' - g') :=
  h.over.sub k.over

theorem trans {r : Link q F' F''} {s : Link q G' G''} {f''}
    (h : l.relHom m f f') (k : r.relHom s f' f'') :
    (r.comp l).relHom (s.comp m) f f'' :=
  h.over.trans k.over

theorem pre (h : l.relHom m f f') (a : LexChart.Pre T S) :
    (l.pre a).relHom (m.pre a) (f.pre a) (f'.pre a) :=
  h.over.pre a

end relHom

namespace relIso
variable {l m n} {e : F.Iso G} {e' : F'.Iso G'}

theorem hom (h : l.relIso m e e') : l.relHom m e.hom e'.hom := h
theorem over (h : l.relIso m e e') : l.over.relIso m.over e.over e'.over := h
theorem gen (h : l.relIso m e e') : l.gen.relIso m.gen e.gen e'.gen := h.hom.gen
theorem eq (h : l.relIso m e e') : l.mapIso m e = e' := Iso.ext h.over.eq

theorem app (h : l.relIso m e e') (U) :
    (l.link U).relIso (m.link U) (e.app U) (e'.app U) := h.over.app U

theorem trans (h : l.relIso m e e') {d d'} (k : m.relIso n d d') :
    l.relIso n (e.trans d) (e'.trans d') :=
  h.over.trans k.over

theorem symm (h : l.relIso m e e') : m.relIso l e.symm e'.symm := h.over.symm

theorem trans_link {r : Link q F' F''} {s : Link q G' G''} {e''}
    (h : l.relIso m e e') (k : r.relIso s e' e'') :
    (r.comp l).relIso (s.comp m) e e'' :=
  h.over.trans_link k.over

theorem pre (h : l.relIso m e e') (a : LexChart.Pre T S) :
    (l.pre a).relIso (m.pre a) (e.pre a) (e'.pre a) :=
  h.over.pre a

end relIso

end Link

variable (p)

theorem Acyclic.push {V} (h : F.Acyclic V) : (F.push p).Acyclic V := h.over.push p.C
theorem Exact.push (h : F.Exact) : (F.push p).Exact := h.over.push p.C

theorem rootLink_link (F : BLex S A) (U) :
    (F.rootLink p).link U = p.root (F.obj U) := rfl

def Hom.push (f : F.Hom G) : (F.push p).Hom (G.push p) where
  over := f.over.push p.C
  gen := f.gen.push p.G
  comm :=
    ((F.rootLink p).comm.relHom (G.rootLink p).comm
      f.comm (LexMod.Link.rel_push p.C f.over)).mpr (LexMod.Link.rel_push p.G f.gen)

@[simp] theorem Hom.push_over (f : F.Hom G) : (f.push p).over = f.over.push p.C := rfl
@[simp] theorem Hom.push_gen (f : F.Hom G) : (f.push p).gen = f.gen.push p.G := rfl

def Iso.push (e : F.Iso G) : (F.push p).Iso (G.push p) where
  over := e.over.push p.C
  gen := e.gen.push p.G
  comm := (e.hom.push p).comm

@[simp] theorem Iso.push_over (e : F.Iso G) : (e.push p).over = e.over.push p.C := rfl
@[simp] theorem Iso.push_gen (e : F.Iso G) : (e.push p).gen = e.gen.push p.G := rfl

theorem Link.rel_push (f : F.Hom G) :
    (F.rootLink p).relHom (G.rootLink p) f (f.push p) :=
  LexMod.Link.rel_push p.C f.over

theorem Link.rel_pushIso (e : F.Iso G) :
    (F.rootLink p).relIso (G.rootLink p) e (e.push p) :=
  LexMod.Link.rel_pushIso p.C e.over

end OAI.NumberTheory.BSD.BLex
