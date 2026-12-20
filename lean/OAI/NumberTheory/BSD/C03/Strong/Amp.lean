module

public import OAI.NumberTheory.BSD.C03.Strong.Map
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C03.ProjAttr
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# Amplification: tensor with a bundle as an arithmetic map

We name `X.tensLeft` the map with X at left. `X.tensLeftLink Y` is preferred
over the root link, since the target bundle is literally `X ⊗ᵦ Y` rather than
just a bundle with the right objects.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {C D : Stage} [C.Tensor] [D.Tensor] {F : AddFun C D} [F.Monoidal]
variable {X Y : C.Obj} {x y : D.Obj}
variable (l : F.Link X x) (m : F.Link Y y)

def tensLeftSquare : Square F F X.tensLeft x.tensLeft where
  app Z := (l.tens (F.root Z)).iso
  naturality f := (l.rel_id.tens (F.root_rel_map f)).comm

theorem compat_tensLeft :
    l.tensLeftSquare.Compat m (l.tens m)
      (X.tensLeft.root Y) (x.tensLeft.root y) := by
  have h : (F.root Y).relHom m Y.id m.iso.hom := by
    rw [← root_change]
    exact ((F.root Y).rel_change m).hom
  have e := (l.rel_id.tens h).comm
  rw [Obj.id_tens_id] at e
  apply Square.compat_iff _ |>.mpr
  exact e

def tensRightSquare : Square F F X.tensRight x.tensRight where
  app Z := ((F.root Z).tens l).iso
  naturality f := ((F.root_rel_map f).tens l.rel_id).comm

theorem compat_tensRight :
    l.tensRightSquare.Compat m (m.tens l)
      (X.tensRight.root Y) (x.tensRight.root y) := by
  have h : (F.root Y).relHom m Y.id m.iso.hom := by
    rw [← root_change]
    exact ((F.root Y).rel_change m).hom
  have e := (h.tens l.rel_id).comm
  rw [Obj.id_tens_id] at e
  apply Square.compat_iff _ |>.mpr
  exact e

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} [A.Tensor] (X Y : A.Bundle)

@[implicit_reducible] def tensLeft : Map A A where
  C := X.obj.tensLeft
  G := X.fiber.tensLeft
  exactC := X.flat.leftExact
  sq := X.link.tensLeftSquare
  free h := Tensor.tf_tens X.free h

@[implicit_reducible] def tensLeftLink : X.tensLeft.Link Y (X ⊗ᵦ Y) where
  obj := X.obj.tensLeft.root Y.obj
  fiber := X.fiber.tensLeft.root Y.fiber
  comm := X.link.compat_tensLeft Y.link

@[acproj] theorem tensLeft_C : X.tensLeft.C = X.obj.tensLeft := rfl
@[acproj] theorem tensLeft_G : X.tensLeft.G = X.fiber.tensLeft := rfl
@[acproj] theorem tensLeft_sq : X.tensLeft.sq = X.link.tensLeftSquare := rfl

@[acproj] theorem tensLeftLink_obj : (X.tensLeftLink Y).obj = X.obj.tensLeft.root Y.obj := rfl

@[acproj] theorem tensLeftLink_fiber :
    (X.tensLeftLink Y).fiber = X.fiber.tensLeft.root Y.fiber := rfl

theorem tensLeft_scales : X.tensLeft.G.Scales X.rank :=
  X.fiber.scales_tensLeft

@[implicit_reducible] def tensRight : Map A A where
  C := X.obj.tensRight
  G := X.fiber.tensRight
  exactC := X.flat.rightExact
  sq := X.link.tensRightSquare
  free h := Tensor.tf_tens h X.free

@[implicit_reducible] def tensRightLink : X.tensRight.Link Y (Y ⊗ᵦ X) where
  obj := X.obj.tensRight.root Y.obj
  fiber := X.fiber.tensRight.root Y.fiber
  comm := X.link.compat_tensRight Y.link

@[acproj] theorem tensRight_C : X.tensRight.C = X.obj.tensRight := rfl
@[acproj] theorem tensRight_G : X.tensRight.G = X.fiber.tensRight := rfl
@[acproj] theorem tensRight_sq : X.tensRight.sq = X.link.tensRightSquare := rfl

@[acproj] theorem tensRightLink_obj : (X.tensRightLink Y).obj = X.obj.tensRight.root Y.obj := rfl

@[acproj] theorem tensRightLink_fiber :
    (X.tensRightLink Y).fiber = X.fiber.tensRight.root Y.fiber := rfl

theorem tensRight_scales : X.tensRight.G.Scales X.rank :=
  X.fiber.scales_tensRight

theorem tensLeft_degree : X.tensLeft.Degree X.rank X.mass :=
  ⟨fun Z => (X.degree_tens Z).trans (add_comm _ _)⟩

theorem tensRight_degree : X.tensRight.Degree X.rank X.mass :=
  ⟨fun Z => (A.degree_iso (Z.braid X.obj)).trans (X.tensLeft_degree.degree_obj Z)⟩

end OAI.NumberTheory.BSD.AC.Bundle
