module

public import OAI.NumberTheory.Langlands.DG.DGCat.TR
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
import OAI.NumberTheory.Langlands.DG.Strict.ExactProofStrict
import OAI.NumberTheory.Langlands.DG.DGCat.Obj.Trans

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open CategoryTheory

/-- The shift comparison formula uses only the map of complexes. -/
def shiftCmpZ {C : DGCat.{u}} {D : DGCat.{v}} {F : C.Obj → D.Obj}
    (m : ∀ {X Y}, Chain (C.hom X Y) (D.hom (F X) (F Y))) {X n}
    (s : C.Shift X n) (t : D.Shift (F X) n) :
    D.Z (F s.obj) t.obj :=
  ⟨D.comp t.to_ (m s.from_), by
    have h := D.comp_deg t.to_deg (m.deg s.from_deg)
    rw [neg_add_cancel] at h
    exact h, by
    change (D.hom _ _).d _ = 0
    rw [D.d_comp _ t.to_deg,t.d_to,m.d,s.d_from]
    simp⟩

namespace Strict

variable {C : DGCat.{u}} {D : DGCat.{v}} [Stable C] [Stable D] (F : Strict C D)

def shiftMap (n : ℤ) (X : C.Obj) : F.obj ((C.shiftF n).obj X) ⟶ (D.shiftF n).obj (F.obj X) :=
  D.π (shiftCmpZ (@F.map) (C.shift X n) (D.shift (F.obj X) n))

instance (n) (X) : IsIso (F.shiftMap n X) :=
  F.liftChain.cmp_iso n X

@[reassoc] theorem shift_nat (n) {X Y} (f : X ⟶ Y) :
    F.h.map ((C.shiftF n).h.map f) ≫ F.shiftMap n Y =
      F.shiftMap n X ≫ (D.shiftF n).h.map (F.h.map f) :=
  F.liftChain.cmp_nat n f

def shiftIso (n) : (C.shiftF n).h ⋙ F.h ≅ F.h ⋙ (D.shiftF n).h :=
  NatIso.ofComponents (fun X => let e := asIso (F.shiftMap n X); e) (fun f => F.shift_nat n f)

theorem fullTri {X Y Z : C.Obj} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ C.S.obj X}
    (t : C.FullTri f g h) :
    D.FullTri (F.h.map f) (F.h.map g) (F.h.map h ≫ F.shiftMap 1 X) :=
  F.fullTri' t

end Strict

namespace DGCat.Obj

variable {C : DGCat.{0}} {D : DGCat.{v}} [Stable C] [Stable D] (F : Enh C D)

def shiftMap (n : ℤ) (X : C.Obj) : F.ob ((C.shiftF n).obj X) ⟶ (D.shiftF n).obj (F.ob X) :=
  D.π (shiftCmpZ (F := F.ob) (fun {_ _} => F.first) (C.shift X n) (D.shift (F.ob X) n))

instance (n) (X) : IsIso (F.shiftMap n X) :=
  F.liftChain.cmp_iso n X

@[reassoc] theorem shift_nat (n) {X Y} (f : X ⟶ Y) :
    F.h.map ((C.shiftF n).h.map f) ≫ F.shiftMap n Y =
      F.shiftMap n X ≫ (D.shiftF n).h.map (F.h.map f) :=
  F.liftChain.cmp_nat n f

@[reassoc] theorem shift_trans {F G : Enh C D} (η : F ⟶ G) (n) (X) :
    atV η ((C.shiftF n).obj X) ≫ G.shiftMap n X =
      F.shiftMap n X ≫ (D.shiftF n).h.map (atV η X) :=
  shift_trans' η n X

def shiftIso (n) : (C.shiftF n).h ⋙ F.h ≅ F.h ⋙ (D.shiftF n).h :=
  NatIso.ofComponents (fun X => let e := asIso (F.shiftMap n X); e) (fun f => F.shift_nat n f)

theorem fullTri {X Y Z : C.Obj} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ C.S.obj X}
    (t : C.FullTri f g h) :
    D.FullTri (F.h.map f) (F.h.map g) (F.h.map h ≫ F.shiftMap 1 X) :=
  F.fullTri' t

theorem exact : Exact F.h := by
  intro X Y Z f g t
  obtain ⟨h,h'⟩ := DGCat.Tri.full (C := C) t
  exact (F.fullTri h').tri

end DGCat.Obj

end OAI.NumberTheory.Langlands.DG
