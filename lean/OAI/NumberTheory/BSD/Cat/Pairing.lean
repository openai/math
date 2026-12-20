module
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Pairing transport

Some transports have different functors for slots and spectators
(an extra neutral factor on slots). We isolate compatibility with tensor
products in the naturality sense. There is **no** implicit associator/unit
compatibility in this datum. Instead we aim to need just binary operations
for such transports, e.g., appending horizontal factors or quaternionic
tests on the right.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

open Obj

variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]

structure Pairing (F G H : AddFun C D) where
  iso (X Y : C.Obj) : F.obj (X ⊗ₒ Y) ≅ₒ G.obj X ⊗ₒ H.obj Y
  nat {X X' Y Y' : C.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    Sq (iso X Y).hom (iso X' Y').hom (F.map (f ⊗ₕ g)) (G.map f ⊗ₕ H.map g)

variable {F G H : AddFun C D}

def pairing (F : AddFun C D) [F.Monoidal] : Pairing F F F where
  iso := F.tensIso
  nat f g := ⟨F.tensIso_nat f g⟩

namespace Pairing
variable (P : Pairing F G H)

def comp {F' G' H' : AddFun D E} (Q : Pairing F' G' H') (P : Pairing F G H) :
    Pairing (F'.comp F) (G'.comp G) (H'.comp H) where
  iso X Y := (F'.forTensorIso (P.iso X Y)).trans (Q.iso _ _)
  nat f g := ((P.nat f g).map F').vert (Q.nat _ _)

def tensLeft (N : C.Obj) : Pairing N.tensLeft N.tensLeft (.id C) where
  iso X Y := (assoc N X Y).symm
  nat f g := Sq.vinv ⟨assoc_nat N.id f g⟩

def flip (P : Pairing F G H) : Pairing F H G where
  iso X Y := ((F.forTensorIso (X.braid Y)).trans (P.iso Y X)).trans (braid _ _)
  nat f g := (((Sq.mk (braid_nat f g)).map F).vert (P.nat g f)).vert ⟨braid_nat _ _⟩

variable {X X' Y Y' : C.Obj} {x x' y y' : D.Obj}

def link (l : G.Link X x) (m : H.Link Y y) : F.Link (X ⊗ₒ Y) (x ⊗ₒ y) :=
  ⟨(P.iso X Y).trans (l.iso.tens m.iso)⟩

variable {l : G.Link X x} {m : H.Link Y y} {l' : G.Link X' x'} {m' : H.Link Y' y'}

theorem relHom {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {f' : x ⟶ₒ x'} {g' : y ⟶ₒ y'}
    (hf : l.relHom l' f f') (hg : m.relHom m' g g') :
    (P.link l m).relHom (P.link l' m') (f ⊗ₕ g) (f' ⊗ₕ g') := by
  rw [Link.relHom_iff_sq]
  exact (P.nat f g).vert (hf.sq.tens hg.sq)

end Pairing

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
