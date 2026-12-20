module
public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
public import OAI.NumberTheory.BSD.C03.Transport.Link

/-!
# Limits of bundle diagrams

For a transport `P`, a diagram family `X`, and a target diagram `x`,
`P.DLink X x` says that `X` transports to `x`; its data is a bundle link
at each vertex. `P.droot` produces such a link given uniform
integrability. Any two such are canonically isomorphic (`DLink.change`).
Morphisms transport between any pair of links.

This API parallels the one for single systems in `BDiag.Map`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.BSD

variable {I : Type} {E : I → I → Type}
variable {ι : Type*} {A : ι → AC}

def BDiag.UI (u : Ultrafilter ι) (X : ∀ n, BDiag (A n) E) : Prop :=
  ∀ i, AC.UI u (fun n => (X n).obj i)

namespace AC.Transport

variable {u : Ultrafilter ι} {B : AC}
variable [∀ n, (A n).Tensor] [B.Tensor]
variable (P : Transport u A B)
variable {X Y Z : ∀ n, BDiag (A n) E} {x y z : BDiag B E}

structure DLink (X : ∀ n, BDiag (A n) E) (x : BDiag B E) where
  app (i) : P.Link (fun n => (X n).obj i) (x.obj i)
  arrow {i j} (e : E i j) : (app i).relHom (app j) (fun n => (X n).map e) (x.map e)


@[implicit_reducible]
def diagram (h : BDiag.UI u X) : BDiag B E where
  obj i := P.bundle (h i)
  map {i j} e := (P.root (h i)).map (P.root (h j)) (fun n => (X n).map e)

@[implicit_reducible]
def droot (h : BDiag.UI u X) : P.DLink X (P.diagram h) where
  app i := P.root (h i)
  arrow _ := rfl

@[acproj] theorem droot_app (h : BDiag.UI u X) (i) :
    (P.droot h).app i = P.root (h i) := rfl

theorem has_diagram (h : BDiag.UI u X) : ∃ x, Nonempty (P.DLink X x) :=
  ⟨_, ⟨P.droot h⟩⟩

namespace DLink

variable {P} (l : P.DLink X x) (m : P.DLink Y y) (n : P.DLink Z z)

@[ext] theorem ext {l m : P.DLink X x} (h : ∀ i, l.app i = m.app i) : l = m := by
  have h' := funext h
  cases l; cases m; cases h'; rfl

theorem ui (l : P.DLink X x) : BDiag.UI u X := fun i => (l.app i).ui

def relHom (f : ∀ a, X a ⟶ᴰ Y a) (f' : x ⟶ᴰ y) : Prop :=
  ∀ i, (l.app i).relHom (m.app i) (fun a => (f a).app i) (f'.app i)

def relIso (e : ∀ a, X a ≅ᴰ Y a) (e' : x ≅ᴰ y) : Prop :=
  ∀ i, (l.app i).relIso (m.app i) (fun a => (e a).app i) (e'.app i)

section
variable {l m}

theorem of_rel_natural (f : ∀ a, X a ⟶ᴰ Y a)
    {g : ∀ i, x.obj i ⟶ᵦ y.obj i}
    (h : ∀ i, (l.app i).relHom (m.app i) (fun a => (f a).app i) (g i))
    {i j} (e : E i j) :
    g j ∘ᵦ x.map e = y.map e ∘ᵦ g i :=
  Bundle.Hom.ext (((h j).obj.comp (l.arrow e).obj).congr_eq
    ((m.arrow e).obj.comp (h i).obj) (fun a => (f a).obj_natural e))

end

def map (f : ∀ a, X a ⟶ᴰ Y a) : x ⟶ᴰ y where
  app i := (l.app i).map (m.app i) (fun a => (f a).app i)
  natural := of_rel_natural f (fun i => (l.app i).rel_map (m.app i) _)

def mapIso (e : ∀ a, X a ≅ᴰ Y a) : x ≅ᴰ y where
  app i := (l.app i).mapIso (m.app i) (fun a => (e a).app i)
  natural := (l.map m (fun a => (e a).hom)).natural

@[simp] theorem map_app (f : ∀ a, X a ⟶ᴰ Y a) (i) :
    (l.map m f).app i = (l.app i).map (m.app i) (fun a => (f a).app i) := rfl

@[simp] theorem mapIso_app (e : ∀ a, X a ≅ᴰ Y a) (i) :
    (l.mapIso m e).app i = (l.app i).mapIso (m.app i) (fun a => (e a).app i) := rfl

@[simp] theorem mapIso_hom (e : ∀ a, X a ≅ᴰ Y a) :
    (l.mapIso m e).hom = l.map m (fun a => (e a).hom) := rfl

theorem rel_map (f : ∀ a, X a ⟶ᴰ Y a) : l.relHom m f (l.map m f) := fun _ => rfl

theorem rel_mapIso (e : ∀ a, X a ≅ᴰ Y a) : l.relIso m e (l.mapIso m e) := fun _ => rfl

theorem rel_id : l.relHom l (fun a => (X a).id) x.id := fun i => (l.app i).obj.rel_id

theorem rel_zero : l.relHom m 0 0 := fun i => (l.app i).obj.rel_zero (m.app i).obj

theorem rel_refl : l.relIso l (fun _ => .refl _) (.refl _) := l.rel_id

namespace relHom
variable {l m n} {f g : ∀ a, X a ⟶ᴰ Y a} {f' g' : x ⟶ᴰ y}

theorem eq (h : l.relHom m f f') : l.map m f = f' := BDiag.Hom.ext fun i => (h i).eq

theorem unique (h : l.relHom m f f') (h' : l.relHom m f g') : f' = g' :=
  h.eq.symm.trans h'.eq

theorem congr_eq (h : l.relHom m f f') (k : l.relHom m g g') (e : ∀ a, f a = g a) :
    f' = g' := h.unique ((funext e).symm ▸ k)

theorem add (h : l.relHom m f f') (k : l.relHom m g g') :
    l.relHom m (f + g) (f' + g') := fun i =>
  ((l.app i).obj.map_add (m.app i).obj _ _).trans
    (congrArg₂ _ (h i).obj.eq (k i).obj.eq)

theorem comp {g : ∀ a, Y a ⟶ᴰ Z a} {g' : y ⟶ᴰ z}
    (k : m.relHom n g g') (h : l.relHom m f f') :
    l.relHom n (fun a => g a ∘ᴰ f a) (g' ∘ᴰ f') := fun i => (k i).obj.comp (h i).obj

end relHom

namespace relIso
variable {l m n} {e f : ∀ a, X a ≅ᴰ Y a} {e' f' : x ≅ᴰ y}

theorem hom (h : l.relIso m e e') : l.relHom m (fun a => (e a).hom) e'.hom := h

theorem eq (h : l.relIso m e e') : l.mapIso m e = e' :=
  BDiag.Iso.hom_injective h.hom.eq

theorem unique (h : l.relIso m e e') (k : l.relIso m e f') : e' = f' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relIso m e e') (k : l.relIso m f f') (hef : ∀ a, e a = f a) :
    e' = f' := h.unique ((funext hef).symm ▸ k)

theorem symm (h : l.relIso m e e') : m.relIso l (fun a => (e a).symm) e'.symm :=
  fun i => (h i).obj.symm

theorem trans {f : ∀ a, Y a ≅ᴰ Z a} {f' : y ≅ᴰ z}
    (h : l.relIso m e e') (k : m.relIso n f f') :
    l.relIso n (fun a => (e a).trans (f a)) (e'.trans f') := k.hom.comp h.hom

end relIso

@[simp] theorem map_id : l.map l (fun a => (X a).id) = x.id := l.rel_id.eq

@[simp] theorem map_zero : l.map m 0 = 0 := (l.rel_zero m).eq

@[simp] theorem map_add (f g : ∀ a, X a ⟶ᴰ Y a) :
    l.map m (f + g) = l.map m f + l.map m g :=
  ((l.rel_map m f).add (l.rel_map m g)).eq

def mapAdd : (∀ a, X a ⟶ᴰ Y a) →+ (x ⟶ᴰ y) where
  toFun := l.map m
  map_zero' := l.map_zero m
  map_add' := l.map_add m

@[simp] theorem map_neg (f : ∀ a, X a ⟶ᴰ Y a) :
    l.map m (-f) = -l.map m f := _root_.map_neg (l.mapAdd m) f

@[simp] theorem map_sub (f g : ∀ a, X a ⟶ᴰ Y a) :
    l.map m (f - g) = l.map m f - l.map m g := _root_.map_sub (l.mapAdd m) f g

theorem map_comp (g : ∀ a, Y a ⟶ᴰ Z a) (f : ∀ a, X a ⟶ᴰ Y a) :
    l.map n (fun a => g a ∘ᴰ f a) = m.map n g ∘ᴰ l.map m f :=
  ((m.rel_map _ _).comp (l.rel_map m f)).eq

@[simp] theorem mapIso_refl : l.mapIso l (fun _ => .refl _) = .refl _ := l.rel_refl.eq

@[simp] theorem mapIso_symm (e : ∀ a, X a ≅ᴰ Y a) :
    m.mapIso l (fun a => (e a).symm) = (l.mapIso m e).symm := (l.rel_mapIso m e).symm.eq

theorem mapIso_trans (e : ∀ a, X a ≅ᴰ Y a) (f : ∀ a, Y a ≅ᴰ Z a) :
    l.mapIso n (fun a => (e a).trans (f a)) = (l.mapIso m e).trans (m.mapIso n f) :=
  ((l.rel_mapIso m e).trans (m.rel_mapIso n f)).eq

def change (m : P.DLink X y) : x ≅ᴰ y where
  app i := (l.app i).change (m.app i)
  natural := of_rel_natural (fun a => (X a).id) (fun i => ((l.app i).rel_change (m.app i)).hom)

@[simp] theorem change_app (m : P.DLink X y) (i) :
    (l.change m).app i = (l.app i).change (m.app i) := rfl

theorem rel_change (m : P.DLink X y) :
    l.relIso m (fun _ => .refl _) (l.change m) := fun i => (l.app i).rel_change _

@[simp] theorem change_self : l.change l = .refl _ := (l.rel_change l).unique l.rel_refl

@[simp] theorem change_trans (m : P.DLink X y) (n : P.DLink X z) :
    (l.change m).trans (m.change n) = l.change n :=
  ((l.rel_change m).trans (m.rel_change n)).congr_eq (l.rel_change n) (by simp)

@[simp] theorem symm_change (m : P.DLink X y) :
    (l.change m).symm = m.change l :=
  (l.rel_change m).symm.congr_eq (m.rel_change l) (by simp)

theorem eq_of_rel_id {l m : P.DLink X x} (h : l.relHom m (fun a => (X a).id) x.id) : l = m :=
  DLink.ext fun i => Link.eq_of_rel_id (h i)

theorem change_map {x' y'} (l' : P.DLink X x') (m' : P.DLink Y y') (f : ∀ a, X a ⟶ᴰ Y a) :
    (m.change m').hom ∘ᴰ l.map m f = l'.map m' f ∘ᴰ (l.change l').hom :=
  ((m.rel_change m').hom.comp (l.rel_map m f)).congr_eq
    ((l'.rel_map m' f).comp (l.rel_change l').hom)
    (by simp)

section Pull
variable {J : Type} {R : J → J → Type} (σ : J → I) (r : ∀ {i j}, R i j → E (σ i) (σ j))

@[implicit_reducible] def pull : P.DLink (fun a => (X a).pull σ r) (x.pull σ r) where
  app i := l.app (σ i)
  arrow e := l.arrow (r e)

theorem relHom.pull {f : ∀ a, X a ⟶ᴰ Y a} {f' : x ⟶ᴰ y} {l : P.DLink X x} {m : P.DLink Y y}
    (h : l.relHom m f f') :
    (l.pull σ r).relHom (m.pull σ r) (fun a => (f a).pull σ r) (f'.pull σ r) := fun i => h (σ i)

end Pull

def iso : P.diagram l.ui ≅ᴰ x where
  app i := (l.app i).iso
  natural := of_rel_natural (l := P.droot l.ui) (m := l) (fun a => (X a).id)
    (fun i => (l.app i).root_rel.hom)

@[acproj] theorem iso_app (i) : l.iso.app i = (l.app i).iso := rfl

theorem root_rel : (P.droot l.ui).relIso l (fun _ => .refl _) l.iso :=
  fun i => (l.app i).root_rel

theorem droot_change : (P.droot l.ui).change l = l.iso :=
  ((P.droot l.ui).rel_change l).unique l.root_rel

theorem relHom.congr' {l : P.DLink X x} {m : P.DLink Y y}
    {f g : ∀ a, X a ⟶ᴰ Y a} {f' : x ⟶ᴰ y} (h : l.relHom m f f')
    (he : ∀ i, ∀ᶠ a in (u : Filter ι), (f a).app i = (g a).app i) :
    l.relHom m g f' :=
  fun i => (h i).congr' (he i)

theorem arrow_of_iso (e : x ≅ᴰ y)
    (g : ∀ i a, (X a).obj i ⟶ᵦ (Y a).obj i)
    {k : ∀ i, P.Link (fun a => (Y a).obj i) (y.obj i)}
    (h : ∀ i, (l.app i).relHom (k i) (g i) (e.app i).hom)
    {i j} (r : E i j)
    (hn : ∀ᶠ a in (u : Filter ι), g j a ∘ᵦ (X a).map r = (Y a).map r ∘ᵦ g i a) :
    (k i).relHom (k j) (fun a => (Y a).map r) (y.map r) := by
  rw [Link.relHom_iff]
  apply ((e.app i).cancel_right _ _).mp
  rw [← e.natural]
  exact (((k i).rel_map (k j) _).comp (h i)).unique
    (((h j).comp (l.arrow r)).congr' hn)

@[implicit_reducible]
def relink (e : x ≅ᴰ y) : P.DLink X y where
  app i := (l.app i).relink (e.app i)
  arrow r := l.arrow_of_iso e (fun _ _ => Bundle.id _)
    (fun i => ((l.app i).rel_relink _).hom) r (by simp)

@[acproj] theorem relink_app (e : x ≅ᴰ y) (i) :
    (l.relink e).app i = (l.app i).relink (e.app i) := rfl

theorem rel_relink (e : x ≅ᴰ y) : l.relIso (l.relink e) (fun _ => .refl _) e :=
  fun i => (l.app i).rel_relink _

@[simp] theorem change_relink (e : x ≅ᴰ y) : l.change (l.relink e) = e :=
  (l.rel_change _).unique (l.rel_relink e)

theorem eq_of_change {l : P.DLink X x} {m n : P.DLink X y}
    (h : l.change m = l.change n) : m = n := by
  have hc : m.change n = .refl _ := by
    rw [← change_trans m l n, ← h, change_trans, change_self]
  have hr := m.rel_change n
  rw [hc] at hr
  exact eq_of_rel_id hr.hom

@[simp] theorem relink_change (m : P.DLink X y) :
    l.relink (l.change m) = m :=
  eq_of_change (l.change_relink _)

@[implicit_reducible]
def move (e : ∀ a, X a ≅ᴰ Y a) (p : x ≅ᴰ y) : P.DLink Y y where
  app i := (l.app i).move (fun a => (e a).app i) (p.app i)
  arrow r := l.arrow_of_iso p (fun i a => ((e a).app i).hom)
    (fun i => ((l.app i).rel_move _ _).hom) r (.of_forall fun a => (e a).natural r)

theorem rel_move (e : ∀ a, X a ≅ᴰ Y a) (p : x ≅ᴰ y) :
    l.relIso (l.move e p) e p := fun i => (l.app i).rel_move _ _

section Patch

open Function

variable (e : x ≅ᴰ y)
variable (g : ∀ i a, (X a).obj i ⟶ᵦ (Y a).obj i)
variable (h : ∀ i, ∀ᶠ a in (u : Filter ι), Bijective (g i a).obj)

def patch (hn : ∀ {i j} (r : E i j), ∀ᶠ a in (u : Filter ι),
    g j a ∘ᵦ (X a).map r = (Y a).map r ∘ᵦ g i a) :
    P.DLink Y y where
  app i := (l.app i).patch (g i) (h i) (e.app i)
  arrow r := l.arrow_of_iso e g (fun i => (l.app i).rel_patch _ (h i) _) r (hn r)

theorem rel_patch (hn) (i) :
    (l.app i).relHom ((l.patch e g h hn).app i) (g i) (e.app i).hom :=
  (l.app i).rel_patch _ (h i) _

end Patch

/-! ## Tensor -/

variable {M N : ∀ a, (A a).Bundle} {c d : B.Bundle}

@[implicit_reducible]
def rten (s : P.Link M c) : P.DLink (fun a => (X a).rten (M a)) (x.rten c) where
  app i := (l.app i).tens s
  arrow r := (l.arrow r).obj.tens s.obj.rel_id

@[acproj] theorem rten_app (s : P.Link M c) (i) :
    (l.rten s).app i = (l.app i).tens s := rfl

section
variable {l m} {s : P.Link M c} {t : P.Link N d}

theorem relHom.rten {f : ∀ a, X a ⟶ᴰ Y a} {f' : x ⟶ᴰ y}
    {g : ∀ a, M a ⟶ᵦ N a} {g' : c ⟶ᵦ d}
    (h : l.relHom m f f') (k : s.relHom t g g') :
    (l.rten s).relHom (m.rten t) (fun a => (f a).rten (g a)) (f'.rten g') :=
  fun i => (h i).obj.tens k.obj

theorem relIso.rten {f : ∀ a, X a ≅ᴰ Y a} {f' : x ≅ᴰ y}
    {g : ∀ a, M a ≅ᵦ N a} {g' : c ≅ᵦ d}
    (h : l.relIso m f f') (k : s.relIso t g g') :
    (l.rten s).relIso (m.rten t) (fun a => (f a).rten (g a)) (f'.rten g') :=
  h.hom.rten k.hom

end

@[implicit_reducible]
def lten (s : P.Link M c) : P.DLink (fun a => (X a).lten (M a)) (x.lten c) where
  app i := s.tens (l.app i)
  arrow r := s.obj.rel_id.tens (l.arrow r).obj

@[acproj] theorem lten_app (s : P.Link M c) (i) :
    (l.lten s).app i = s.tens (l.app i) := rfl

section
variable {l m} {s : P.Link M c} {t : P.Link N d}

theorem relHom.lten {f : ∀ a, X a ⟶ᴰ Y a} {f' : x ⟶ᴰ y}
    {g : ∀ a, M a ⟶ᵦ N a} {g' : c ⟶ᵦ d}
    (h : l.relHom m f f') (k : s.relHom t g g') :
    (l.lten s).relHom (m.lten t) (fun a => (f a).lten (g a)) (f'.lten g') :=
  fun i => k.obj.tens (h i).obj

theorem relIso.lten {f : ∀ a, X a ≅ᴰ Y a} {f' : x ≅ᴰ y}
    {g : ∀ a, M a ≅ᵦ N a} {g' : c ≅ᵦ d}
    (h : l.relIso m f f') (k : s.relIso t g g') :
    (l.lten s).relIso (m.lten t) (fun a => (f a).lten (g a)) (f'.lten g') :=
  h.hom.lten k.hom

end

end DLink
end AC.Transport
end OAI.NumberTheory.BSD
