module
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Strong.BundleOps
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Prism

/-!
# Accompanying a family of strong extensions through a transport

This is the compatibility datum for diagonal extensions. It consists
of monoidal stage `Accompanies` data at C and G compatible with taking
fibers. We provide derived bundle links here.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {E B : AC} [∀ i, (A i).Tensor] [E.Tensor] [B.Tensor]
variable (P : Transport u A B)

/-- Identifies F with transport of a family f of strong extensions. -/
structure Accompanies (F : Strong E B) (f : ∀ i, Strong E (A i)) where
  G : P.G.Accompanies F.G fun i => (f i).G
  C : P.C.Accompanies F.C fun i => (f i).C
  monoidalG : G.IsMonoidal
  monoidalC : C.IsMonoidal
  fits : P.square.Fits C G (fun i => (f i).sq) F.sq
  -- included for convenience
  ui {X : E.Bundle} {Y : ∀ i, (A i).Bundle} (l : ∀ i, (f i).Link X (Y i)) : UI u Y

namespace Accompanies

variable {P} {F : Strong E B} {f : ∀ i, Strong E (A i)}
variable (d : P.Accompanies F f)
variable {X : E.Bundle} {Y : ∀ i, (A i).Bundle} {x : B.Bundle}
variable (l : ∀ i, (f i).Link X (Y i)) (r : F.Link X x) (b : P.Link Y x)

@[implicit_reducible] def app (X : E.Bundle) :
    P.Link (fun i => (f i).bundle X) (F.bundle X) where
  obj := d.C.app X.obj
  fiber := d.G.app X.fiber
  ui := d.ui fun i => (f i).root X
  comm := (d.fits.outer_iff_right (fun i => ((f i).root X).comm)
    (d.C.compat_app _) (d.G.compat_app _)).mp (F.root X).comm

@[acproj] theorem app_obj (X : E.Bundle) : (d.app X).obj = d.C.app X.obj := rfl

@[acproj] theorem app_fiber (X : E.Bundle) : (d.app X).fiber = d.G.app X.fiber := rfl

@[implicit_reducible] def link : P.Link Y x where
  obj := d.C.link (fun i => (l i).obj) r.obj
  fiber := d.G.link (fun i => (l i).fiber) r.fiber
  ui := d.ui l
  comm := (d.fits.outer_iff_right (fun i => (l i).comm)
    (d.C.compat_link _ _) (d.G.compat_link _ _)).mp r.comm

@[acproj] theorem link_obj :
    (d.link l r).obj = d.C.link (fun i => (l i).obj) r.obj := rfl

@[acproj] theorem link_fiber :
    (d.link l r).fiber = d.G.link (fun i => (l i).fiber) r.fiber := rfl

@[implicit_reducible] def right : F.Link X x where
  obj := d.C.right (fun i => (l i).obj) b.obj
  fiber := d.G.right (fun i => (l i).fiber) b.fiber
  comm := (d.fits.outer_iff_right (fun i => (l i).comm)
    (d.C.compat_right _ _) (d.G.compat_right _ _)).mpr b.comm

@[acproj] theorem right_obj :
    (d.right l b).obj = d.C.right (fun i => (l i).obj) b.obj := rfl

@[acproj] theorem right_fiber :
    (d.right l b).fiber = d.G.right (fun i => (l i).fiber) b.fiber := rfl

structure Compat : Prop where
  obj : d.C.Compat (fun i => (l i).obj) r.obj b.obj
  fiber : d.G.Compat (fun i => (l i).fiber) r.fiber b.fiber

theorem compat_app (X : E.Bundle) :
    d.Compat (fun i => (f i).root X) (F.root X) (d.app X) :=
  ⟨d.C.compat_app _, d.G.compat_app _⟩

theorem compat_link : d.Compat l r (d.link l r) :=
  ⟨d.C.compat_link _ _, d.G.compat_link _ _⟩

theorem compat_right : d.Compat l (d.right l b) b :=
  ⟨d.C.compat_right _ _, d.G.compat_right _ _⟩

namespace Compat

variable {d l r b}

theorem of_obj (h : d.C.Compat (fun i => (l i).obj) r.obj b.obj) :
    d.Compat l r b := by
  have : d.right l b = r := Map.Link.ext h.right_eq
  exact this ▸ d.compat_right l b

theorem of_fiber (h : d.G.Compat (fun i => (l i).fiber) r.fiber b.fiber) :
    d.Compat l r b := by
  have : d.right l b = r := Map.Link.ext_fiber h.right_eq
  exact this ▸ d.compat_right l b

theorem right_eq (h : d.Compat l r b) : d.right l b = r :=
  Map.Link.ext h.obj.right_eq

private theorem ext {b b' : P.Link Y x} (h : b.obj = b'.obj) (k : b.fiber = b'.fiber) :
    b = b' := by cases b; cases b'; cases h; cases k; rfl

theorem link_eq (h : d.Compat l r b) : d.link l r = b :=
  ext h.obj.link_eq h.fiber.link_eq

theorem recover_cut (h : d.Compat l r b) {S : X.Cut} (hs : X.Good S) :
    b.Recover (fun i => (l i).fiber.cut S) (r.fiber.cut S) where
  all i := (l i).good hs
  rel := h.fiber.cut S
  good := r.good hs
  tendsto := by
    simp only [Map.Link.price_of_good _ hs]
    exact tendsto_const_nhds

theorem recover (h : d.Compat l r b) {S : X.Cut} {V : ∀ i, (Y i).Cut} {s : x.Cut}
    (hs : X.Good S)
    (hl : ∀ i, (l i).fiber.relCut S (V i)) (hr : r.fiber.relCut S s) :
    b.Recover V s := by
  rw [← hr.eq, ← funext fun i => (hl i).eq]
  exact h.recover_cut hs

end Compat

@[simp] theorem link_right : d.link l (d.right l b) = b :=
  (d.compat_right l b).link_eq

@[simp] theorem right_link : d.right l (d.link l r) = r :=
  (d.compat_link l r).right_eq

end Accompanies
end OAI.NumberTheory.BSD.AC.Transport
