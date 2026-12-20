module

public import OAI.NumberTheory.BSD.C03.Maps
public import OAI.NumberTheory.BSD.Cat.Link

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

structure Map (A A' : AC) where
  G : AddFun A.G A'.G
  C : AddFun A.C A'.C
  [exactG : G.Exact]
  [exactC : C.Exact]
  sq : AddFun.Square A.η A'.η C G
  free {X} (hx : TF X) : TF (C.obj X)

attribute [instance] Map.exactG Map.exactC

namespace Map

variable {A A' A'' : AC} (F : Map A A')

@[implicit_reducible] def id (A : AC) : Map A A where
  G := AddFun.id A.G
  C := AddFun.id A.C
  sq := .refl _
  free h := h

@[implicit_reducible] def comp (H : Map A' A'') (F : Map A A') : Map A A'' where
  G := H.G.comp F.G
  C := H.C.comp F.C
  sq := F.sq.horiz H.sq
  free h := H.free (F.free h)

/-- Volume preservation at generic fiber implies likewise on the arithmetic side. -/
instance [F.G.Vol] : F.C.Vol where
  vol_obj X := by
    calc
      (F.C.obj X).vol = (A'.η.obj (F.C.obj X)).vol := (A'.vol_η _).symm
      _ = (F.G.obj (A.η.obj X)).vol := (F.sq.app X).vol_eq
      _ = X.vol := (F.G.vol_obj _).trans (A.vol_η X)

/-- Affine law of degrees. -/
structure Degree (c t : ℝ) : Prop where
  degree_obj (X) : A'.degree (F.C.obj X) = c * A.degree X + t * X.vol

/-- Preservation of degree. -/
class PresDegree : Prop where
  degree_obj (X) : A'.degree (F.C.obj X) = A.degree X

instance : (id A).PresDegree := ⟨fun _ => rfl⟩

theorem degree_obj [F.PresDegree] (X) : A'.degree (F.C.obj X) = A.degree X :=
  PresDegree.degree_obj X

instance (H : Map A' A'') [F.PresDegree] [H.PresDegree] : (H.comp F).PresDegree :=
  ⟨fun X => (H.degree_obj _).trans (F.degree_obj X)⟩

theorem presDegree_iff : F.PresDegree ↔ F.Degree 1 0 := by
  constructor
  · intro h
    exact ⟨fun X => by simp [F.degree_obj]⟩
  · intro h
    exact ⟨fun X => by simpa using h.degree_obj X⟩

theorem degree [F.PresDegree] : F.Degree 1 0 := F.presDegree_iff.mp inferInstance

/-- Identification of image of a bundle with a bundle, with explicit
links on arithmetic and generic objects. -/
structure Link (B : A.Bundle) (B' : A'.Bundle) where
  obj : F.C.Link B.obj B'.obj
  fiber : F.G.Link B.fiber B'.fiber
  comm : F.sq.Compat B.link B'.link obj fiber

/-- Action on bundles. -/
@[implicit_reducible] def bundle (B : A.Bundle) : A'.Bundle where
  obj := F.C.obj B.obj
  fiber := F.G.obj B.fiber
  link := ⟨(F.sq.app _).trans (F.G.mapIso B.link.iso)⟩
  free := F.free B.free

@[implicit_reducible] def root (B : A.Bundle) : F.Link B (F.bundle B) where
  obj := F.C.root _
  fiber := F.G.root _
  comm := by
    apply AddFun.Link.ext
    apply Obj.Iso.ext_hom
    change _ ∘ₒ A'.η.map (F.C.obj B.obj).id = _
    rw [A'.η.map_id]; rfl

namespace Link

@[implicit_reducible] def id (B : A.Bundle) : (Map.id A).Link B B where
  obj := .id _
  fiber := .id _
  comm := by
    apply AddFun.Link.ext
    apply Obj.Iso.ext_hom
    change _ ∘ₒ A.η.map B.obj.id = _
    rw [A.η.map_id]; rfl

variable {F} {B D : A.Bundle} {B' D' : A'.Bundle} (l : F.Link B B') (m : F.Link D D')

def relHom (f : B ⟶ᵦ D) (f' : B' ⟶ᵦ D') : Prop :=
  l.obj.relHom m.obj f.obj f'.obj

def relIso (e : B ≅ᵦ D) (e' : B' ≅ᵦ D') : Prop :=
  l.obj.relIso m.obj e.obj e'.obj

section
include l

theorem mass_degree {c t} (h : F.Degree c t) :
    B'.mass = c * B.mass + t * B.rank := by
  simpa [Bundle.mass] using (A'.degree_iso l.obj.iso).symm.trans (h.degree_obj B.obj)

theorem mass_eq [F.PresDegree] : B'.mass = B.mass := by
  simpa using l.mass_degree F.degree

theorem rank_eq [F.G.Vol] : B'.rank = B.rank := l.fiber.vol

end

@[ext] theorem ext {l m : F.Link B B'} (h : l.obj = m.obj) : l = m := by
  cases l; cases m; cases h
  congr 1
  exact AddFun.Square.Compat.bottom_unique (by assumption) (by assumption)

/-- Compose across two arithmetic maps. -/
@[implicit_reducible] def comp {H : Map A' A''} {B'' : A''.Bundle}
    (k : H.Link B' B'') (l : F.Link B B') : (H.comp F).Link B B'' where
  obj := k.obj.comp l.obj
  fiber := k.fiber.comp l.fiber
  comm := l.comm.horiz k.comm

def map (f : B ⟶ᵦ D) : B' ⟶ᵦ D' where
  obj := l.obj.map m.obj f.obj
  fiber := l.fiber.map m.fiber f.fiber
  comm := (l.comm.relHom m.comm f.comm rfl).mpr rfl

theorem rel_map (f : B ⟶ᵦ D) : l.relHom m f (l.map m f) := rfl

@[simp] theorem map_obj (f : B ⟶ᵦ D) :
    (l.map m f).obj = l.obj.map m.obj f.obj := rfl

@[simp] theorem map_fiber (f : B ⟶ᵦ D) :
    (l.map m f).fiber = l.fiber.map m.fiber f.fiber := rfl

def mapIso (e : B ≅ᵦ D) : B' ≅ᵦ D' where
  obj := l.obj.mapIso m.obj e.obj
  fiber := l.fiber.mapIso m.fiber e.fiber
  comm := (l.map m e.hom).comm

theorem rel_mapIso (e : B ≅ᵦ D) : l.relIso m e (l.mapIso m e) := rfl

@[simp] theorem mapIso_obj (e : B ≅ᵦ D) :
    (l.mapIso m e).obj = l.obj.mapIso m.obj e.obj := rfl

@[simp] theorem mapIso_fiber (e : B ≅ᵦ D) :
    (l.mapIso m e).fiber = l.fiber.mapIso m.fiber e.fiber := rfl

@[simp] theorem mapIso_hom (e : B ≅ᵦ D) :
    (l.mapIso m e).hom = l.map m e.hom := rfl

section
variable {l m} {f : B ⟶ᵦ D} {f' : B' ⟶ᵦ D'} {e : B ≅ᵦ D} {e' : B' ≅ᵦ D'}

theorem relHom.eq (h : l.relHom m f f') : l.map m f = f' := Bundle.Hom.ext h

theorem relHom.obj (h : l.relHom m f f') :
    l.obj.relHom m.obj f.obj f'.obj := h

theorem relHom.fiber (h : l.relHom m f f') :
    l.fiber.relHom m.fiber f.fiber f'.fiber := by rw [← h.eq]; rfl

theorem relIso.hom (h : l.relIso m e e') : l.relHom m e.hom e'.hom := h

theorem relIso.obj (h : l.relIso m e e') :
    l.obj.relIso m.obj e.obj e'.obj := h

theorem relIso.fiber (h : l.relIso m e e') :
    l.fiber.relIso m.fiber e.fiber e'.fiber := h.hom.fiber

theorem relIso.eq (h : l.relIso m e e') : l.mapIso m e = e' := Bundle.Iso.ext h.obj.eq

end

/-- Change of target representative linked to the same source. -/
def change (m : F.Link B D') : B' ≅ᵦ D' where
  obj := l.obj.change m.obj
  fiber := l.fiber.change m.fiber
  comm :=
    (l.comm.relHom m.comm B.link.rel_id (l.obj.rel_change m.obj).hom).mpr
      (l.fiber.rel_change m.fiber).hom

theorem rel_change (m : F.Link B D') : l.relIso m (.refl _) (l.change m) :=
  l.obj.rel_change m.obj

@[simp] theorem change_obj (m : F.Link B D') :
    (l.change m).obj = l.obj.change m.obj := rfl

@[simp] theorem change_fiber (m : F.Link B D') :
    (l.change m).fiber = l.fiber.change m.fiber := rfl

/-- Modify a link by an isomorphism on targets. -/
@[implicit_reducible] def relink (e : B' ≅ᵦ D') : F.Link B D' where
  obj := l.obj.relink e.obj
  fiber := l.fiber.relink e.fiber
  comm := by
    apply F.sq.compat_iff.mpr
    change _ ∘ₒ A'.η.map (e.obj.hom ∘ₒ l.obj.iso.hom) = _
    rw [A'.η.map_comp, ← Hom.assoc, e.comm.hom.comm, Hom.assoc, l.comm.comm]
    rfl

/-- Identification with the standard image. -/
def iso : F.bundle B ≅ᵦ B' where
  obj := l.obj.iso
  fiber := l.fiber.iso
  comm := by
    apply AddFun.Link.relHom_iff _ _ |>.mpr
    exact l.comm.comm

@[simp] theorem iso_obj : l.iso.obj = l.obj.iso := rfl

@[simp] theorem iso_fiber : l.iso.fiber = l.fiber.iso := rfl

end Link

/-- A choice of `Map` over a given generic functor. -/
structure Fiber (A A' : AC) (G : AddFun A.G A'.G) where
  C : AddFun A.C A'.C
  [exactG : G.Exact]
  [exactC : C.Exact]
  sq : AddFun.Square A.η A'.η C G
  free {X} (hx : TF X) : TF (C.obj X)

@[implicit_reducible] def Fiber.toMap {G : AddFun A.G A'.G} (s : Fiber A A' G) :
    Map A A' := { s with G }

@[implicit_reducible] def toFiber : Fiber A A' F.G := { F with }

end Map
end OAI.NumberTheory.BSD.AC
