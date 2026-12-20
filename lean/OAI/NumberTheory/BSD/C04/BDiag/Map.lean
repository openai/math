module
public import OAI.NumberTheory.BSD.C04.BDiag
public import OAI.NumberTheory.BSD.C03.Strong.Map

/-!
# Diagram links under arithmetic category maps

For `F : Map A B` use `l : F.DLink X x` between diagrams of same shape.
Vertex components `l.app i` govern arrow compatibility (`l.arrow e`).
Together with another `m`, have `l.relHom m f f'`, `l.map m f` analogously
for diagram morphisms. Establishes basic API, including relinking and
existence (`F.droot X` links `X` to `F.diag X`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Map

variable {A B C : AC} {I : Type} {E : I → I → Type}
variable (F : Map A B) {H : Map B C}

/-- A link of diagrams over an arithmetic functor. -/
structure DLink (X : BDiag A E) (x : BDiag B E) where
  app (i) : F.Link (X.obj i) (x.obj i)
  arrow {i j} (e : E i j) : (app i).relHom (app j) (X.map e) (x.map e)

@[implicit_reducible] def diag (X : BDiag A E) : BDiag B E where
  obj i := F.bundle (X.obj i)
  map e := (F.root _).map (F.root _) (X.map e)

@[implicit_reducible] def droot (X : BDiag A E) : F.DLink X (F.diag X) where
  app _ := F.root _
  arrow _ := rfl

@[simp] theorem droot_app (X : BDiag A E) (i) : (F.droot X).app i = F.root (X.obj i) := rfl

namespace DLink

variable {F} {X Y Z : BDiag A E} {x y z : BDiag B E} {u v : BDiag C E}
variable (l : F.DLink X x) (m : F.DLink Y y) (n : F.DLink Z z)

@[ext] theorem ext {l m : F.DLink X x} (h : ∀ i, l.app i = m.app i) : l = m := by
  have h' := funext h
  cases l; cases m; cases h'; rfl

@[implicit_reducible]
def id (X : BDiag A E) : (Map.id A).DLink X X where
  app _ := Link.id _
  arrow _ := AddFun.Link.id_map _

@[simp] theorem id_app (X : BDiag A E) (i) : (id X).app i = Link.id (X.obj i) := rfl

@[implicit_reducible]
def comp (k : H.DLink x u) (l : F.DLink X x) : (H.comp F).DLink X u where
  app i := (k.app i).comp (l.app i)
  arrow e := (l.arrow e).obj.trans (k.arrow e).obj

@[simp] theorem comp_app (k : H.DLink x u) (l : F.DLink X x) (i) :
    (k.comp l).app i = (k.app i).comp (l.app i) := rfl

def relHom (f : X ⟶ᴰ Y) (f' : x ⟶ᴰ y) : Prop :=
  ∀ i, (l.app i).relHom (m.app i) (f.app i) (f'.app i)

def relIso (e : X ≅ᴰ Y) (e' : x ≅ᴰ y) : Prop :=
  ∀ i, (l.app i).relIso (m.app i) (e.app i) (e'.app i)

section
variable {l m}

theorem of_rel_natural (f : X ⟶ᴰ Y)
    {g : ∀ i, x.obj i ⟶ᵦ y.obj i}
    (h : ∀ i, (l.app i).relHom (m.app i) (f.app i) (g i))
    {i j} (e : E i j) :
    g j ∘ᵦ x.map e = y.map e ∘ᵦ g i :=
  Bundle.Hom.ext (((h j).obj.comp (l.arrow e).obj).congr_eq
    ((m.arrow e).obj.comp (h i).obj) (f.obj_natural e))

end

def map (f : X ⟶ᴰ Y) : x ⟶ᴰ y where
  app i := (l.app i).map (m.app i) (f.app i)
  natural := of_rel_natural f (fun i => (l.app i).rel_map (m.app i) _)

def mapIso (e : X ≅ᴰ Y) : x ≅ᴰ y where
  app i := (l.app i).mapIso (m.app i) (e.app i)
  natural := (l.map m e.hom).natural

@[simp] theorem map_app (f : X ⟶ᴰ Y) (i) :
    (l.map m f).app i = (l.app i).map (m.app i) (f.app i) := rfl

@[simp] theorem mapIso_app (e : X ≅ᴰ Y) (i) :
    (l.mapIso m e).app i = (l.app i).mapIso (m.app i) (e.app i) := rfl

@[simp] theorem mapIso_hom (e : X ≅ᴰ Y) :
    (l.mapIso m e).hom = l.map m e.hom := rfl

theorem rel_map (f : X ⟶ᴰ Y) : l.relHom m f (l.map m f) := fun _ => rfl

theorem rel_mapIso (e : X ≅ᴰ Y) : l.relIso m e (l.mapIso m e) := fun _ => rfl

theorem rel_id : l.relHom l X.id x.id := fun i => (l.app i).obj.rel_id

theorem rel_zero : l.relHom m 0 0 := fun i => (l.app i).obj.rel_zero (m.app i).obj

theorem rel_refl : l.relIso l (.refl _) (.refl _) := l.rel_id

namespace relHom
variable {l m n} {f g : X ⟶ᴰ Y} {f' g' : x ⟶ᴰ y}

theorem eq (h : l.relHom m f f') : l.map m f = f' := BDiag.Hom.ext fun i => (h i).eq

theorem unique (h : l.relHom m f f') (h' : l.relHom m f g') : f' = g' :=
  h.eq.symm.trans h'.eq

theorem congr_eq (h : l.relHom m f f') (k : l.relHom m g g') (e : f = g) :
    f' = g' := h.unique (e.symm ▸ k)

theorem add (h : l.relHom m f f') (k : l.relHom m g g') :
    l.relHom m (f + g) (f' + g') := fun i =>
  ((l.app i).obj.map_add (m.app i).obj _ _).trans
    (congrArg₂ _ (h i).obj.eq (k i).obj.eq)

theorem comp {g : Y ⟶ᴰ Z} {g' : y ⟶ᴰ z}
    (k : m.relHom n g g') (h : l.relHom m f f') :
    l.relHom n (g ∘ᴰ f) (g' ∘ᴰ f') := fun i => (k i).obj.comp (h i).obj

theorem trans {a : H.DLink x u} {b : H.DLink y v} {f'' : u ⟶ᴰ v}
    (h : l.relHom m f f') (k : a.relHom b f' f'') :
    (a.comp l).relHom (b.comp m) f f'' :=
  fun i => (h i).obj.trans (k i).obj

end relHom

namespace relIso
variable {l m n} {e f : X ≅ᴰ Y} {e' f' : x ≅ᴰ y}

theorem hom (h : l.relIso m e e') : l.relHom m e.hom e'.hom := h

theorem eq (h : l.relIso m e e') : l.mapIso m e = e' :=
  BDiag.Iso.hom_injective h.hom.eq

theorem unique (h : l.relIso m e e') (k : l.relIso m e f') : e' = f' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relIso m e e') (k : l.relIso m f f') (hef : e = f) :
    e' = f' := h.unique (hef.symm ▸ k)

theorem symm (h : l.relIso m e e') : m.relIso l e.symm e'.symm :=
  fun i => (h i).obj.symm

theorem trans {f : Y ≅ᴰ Z} {f' : y ≅ᴰ z}
    (h : l.relIso m e e') (k : m.relIso n f f') :
    l.relIso n (e.trans f) (e'.trans f') := k.hom.comp h.hom

theorem trans_link {a : H.DLink x u} {b : H.DLink y v} {e'' : u ≅ᴰ v}
    (h : l.relIso m e e') (k : a.relIso b e' e'') :
    (a.comp l).relIso (b.comp m) e e'' := h.hom.trans k.hom

end relIso

@[simp] theorem map_id : l.map l X.id = x.id := l.rel_id.eq

@[simp] theorem map_zero : l.map m 0 = 0 := (l.rel_zero m).eq

@[simp] theorem map_add (f g : X ⟶ᴰ Y) :
    l.map m (f + g) = l.map m f + l.map m g :=
  ((l.rel_map m f).add (l.rel_map m g)).eq

def mapAdd : (X ⟶ᴰ Y) →+ (x ⟶ᴰ y) where
  toFun := l.map m
  map_zero' := l.map_zero m
  map_add' := l.map_add m

@[simp] theorem map_neg (f : X ⟶ᴰ Y) :
    l.map m (-f) = -l.map m f := _root_.map_neg (l.mapAdd m) f

@[simp] theorem map_sub (f g : X ⟶ᴰ Y) :
    l.map m (f - g) = l.map m f - l.map m g := _root_.map_sub (l.mapAdd m) f g

theorem map_comp (g : Y ⟶ᴰ Z) (f : X ⟶ᴰ Y) :
    l.map n (g ∘ᴰ f) = m.map n g ∘ᴰ l.map m f :=
  ((m.rel_map _ _).comp (l.rel_map m f)).eq

@[simp] theorem mapIso_refl : l.mapIso l (.refl _) = .refl _ := l.rel_refl.eq

@[simp] theorem mapIso_symm (e : X ≅ᴰ Y) :
    m.mapIso l e.symm = (l.mapIso m e).symm := (l.rel_mapIso m e).symm.eq

theorem mapIso_trans (e : X ≅ᴰ Y) (f : Y ≅ᴰ Z) :
    l.mapIso n (e.trans f) = (l.mapIso m e).trans (m.mapIso n f) :=
  ((l.rel_mapIso m e).trans (m.rel_mapIso n f)).eq

@[simp] theorem comp_map (a : H.DLink x u) (b : H.DLink y v) (f : X ⟶ᴰ Y) :
    (a.comp l).map (b.comp m) f = a.map b (l.map m f) :=
  ((l.rel_map m f).trans (a.rel_map b _)).eq

@[simp] theorem comp_mapIso (a : H.DLink x u) (b : H.DLink y v) (e : X ≅ᴰ Y) :
    (a.comp l).mapIso (b.comp m) e = a.mapIso b (l.mapIso m e) :=
  ((l.rel_mapIso m e).trans_link (a.rel_mapIso b _)).eq

@[simp] theorem id_map (f : X ⟶ᴰ Y) :
    (id X).map (id Y) f = f := by
  apply relHom.eq
  exact fun _ => AddFun.Link.id_map _

@[simp] theorem id_mapIso (e : X ≅ᴰ Y) :
    (id X).mapIso (id Y) e = e := BDiag.Iso.hom_injective (id_map e.hom)

def change (m : F.DLink X y) : x ≅ᴰ y where
  app i := (l.app i).change (m.app i)
  natural := of_rel_natural X.id (fun i => ((l.app i).rel_change (m.app i)).hom)

@[simp] theorem change_app (m : F.DLink X y) (i) :
    (l.change m).app i = (l.app i).change (m.app i) := rfl

theorem rel_change (m : F.DLink X y) :
    l.relIso m (.refl X) (l.change m) := fun i => (l.app i).rel_change _

@[simp] theorem change_self : l.change l = .refl _ := (l.rel_change l).unique l.rel_refl

@[simp] theorem change_trans (m : F.DLink X y) (n : F.DLink X z) :
    (l.change m).trans (m.change n) = l.change n :=
  ((l.rel_change m).trans (m.rel_change n)).congr_eq (l.rel_change n) (by simp)

@[simp] theorem symm_change (m : F.DLink X y) :
    (l.change m).symm = m.change l :=
  (l.rel_change m).symm.congr_eq (m.rel_change l) (by simp)

theorem eq_of_rel_id {l m : F.DLink X x} (h : l.relHom m X.id x.id) : l = m :=
  DLink.ext fun i => Link.ext (AddFun.Link.eq_of_rel_id (h i).obj)

@[implicit_reducible] def relink (e : x ≅ᴰ y) : F.DLink X y where
  app i := (l.app i).relink (e.app i)
  arrow {i j} r := by
    apply (AddFun.Link.relHom_iff _ _).mpr
    change ((e.hom.app j).obj ∘ₒ (l.app j).obj.iso.hom) ∘ₒ _ =
      _ ∘ₒ (e.hom.app i).obj ∘ₒ (l.app i).obj.iso.hom
    rw [Hom.assoc, (l.arrow r).obj.comm, ← Hom.assoc, e.hom.obj_natural, Hom.assoc]

@[simp] theorem relink_app (e : x ≅ᴰ y) (i) :
    (l.relink e).app i = (l.app i).relink (e.app i) := rfl

@[simp] theorem change_relink (e : x ≅ᴰ y) : l.change (l.relink e) = e :=
  BDiag.Iso.ext fun i => Bundle.Iso.ext ((l.app i).obj.change_relink (e.app i).obj)

theorem rel_relink (e : x ≅ᴰ y) : l.relIso (l.relink e) (.refl X) e := by
  simpa using l.rel_change (l.relink e)

@[simp] theorem relink_change (m : F.DLink X y) : l.relink (l.change m) = m :=
  DLink.ext fun i => Link.ext ((l.app i).obj.relink_change (m.app i).obj)

theorem rel_app_iso (i) :
    ((F.droot X).app i).relIso (l.app i) (.refl _) (l.app i).iso := by
  change (F.C.root _).relIso (l.app i).obj (.refl _) (l.app i).obj.iso
  simpa using (F.C.root _).rel_change (l.app i).obj

def iso : F.diag X ≅ᴰ x where
  app i := (l.app i).iso
  natural := of_rel_natural X.id (fun i => (l.rel_app_iso i).hom)

@[simp] theorem iso_app (i) : l.iso.app i = (l.app i).iso := rfl

theorem rel_iso : (F.droot X).relIso l (.refl _) l.iso := l.rel_app_iso

theorem droot_change : (F.droot X).change l = l.iso :=
  ((F.droot X).rel_change l).unique l.rel_iso

theorem change_map {x' y'} (l' : F.DLink X x') (m' : F.DLink Y y') (f : X ⟶ᴰ Y) :
    (m.change m').hom ∘ᴰ l.map m f = l'.map m' f ∘ᴰ (l.change l').hom :=
  ((m.rel_change m').hom.comp (l.rel_map m f)).congr_eq
    ((l'.rel_map m' f).comp (l.rel_change l').hom)
    (by simp)

section Pull
variable {J : Type} {R : J → J → Type} (ι : J → I) (r : ∀ {i j}, R i j → E (ι i) (ι j))

@[implicit_reducible] def pull : F.DLink (X.pull ι r) (x.pull ι r) where
  app i := l.app (ι i)
  arrow e := l.arrow (r e)

theorem relHom.pull {f : X ⟶ᴰ Y} {f' : x ⟶ᴰ y} {l : F.DLink X x} {m : F.DLink Y y}
    (h : l.relHom m f f') :
    (l.pull ι r).relHom (m.pull ι r) (f.pull ι r) (f'.pull ι r) := fun i => h (ι i)

end Pull
end DLink
end OAI.NumberTheory.BSD.AC.Map
