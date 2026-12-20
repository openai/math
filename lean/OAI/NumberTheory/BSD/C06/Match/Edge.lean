module

public import OAI.NumberTheory.BSD.C06.Match.Wire
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.LinkPre

/-!
# Edge links

Place two-factor products in three-factor products as cylinders
using specified links under the amplification functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor]
variable (X Y Z : C.Obj)

abbrev link12 : Z.tensRight.Link (X ⊗ₒ Y) ((X ⊗ₒ Y) ⊗ₒ Z) :=
  Z.tensRight.root (X ⊗ₒ Y)

abbrev link23 : X.tensLeft.Link (Y ⊗ₒ Z) ((X ⊗ₒ Y) ⊗ₒ Z) :=
  (X.tensLeft.root (Y ⊗ₒ Z)).relink (X.assoc Y Z).symm

abbrev link13 : Y.tensLeft.Link (X ⊗ₒ Z) ((X ⊗ₒ Y) ⊗ₒ Z) :=
  (Y.link23 X Z).relink ((Y.braid X).tens (.refl Z))

variable {X Y Z}
variable {X' Y' Z' : C.Obj}

theorem Cut.rel_edge12 (W : (X ⊗ₒ Y).Cut) (Z : C.Obj) :
    (link12 X Y Z).relCut W (W.edge12 Z) := by
  rw [AddFun.Link.relCut, link12, AddFun.root_cut, tensRight_cut, edge12]

theorem Cut.rel_edge23 (W : (Y ⊗ₒ Z).Cut) (X : C.Obj) :
    (link23 X Y Z).relCut W (W.edge23 X) := by
  rw [AddFun.Link.relCut, link23, AddFun.Link.relink_cut, AddFun.root_cut,
    tensLeft_cut, edge23]

theorem Cut.rel_edge13 (W : (X ⊗ₒ Z).Cut) (Y : C.Obj) :
    (link13 X Y Z).relCut W (W.edge13 Y) := by
  rw [AddFun.Link.relCut, link13, AddFun.Link.relink_cut, (W.rel_edge23 Y).eq, edge13]

theorem link12_rel (Z : C.Obj) (f : (X ⊗ₒ Y) ⟶ₒ (X' ⊗ₒ Y')) :
    (link12 X Y Z).relHom (link12 X' Y' Z) f (f ⊗ₕ Z.id) :=
  Z.tensRight.root_rel_map f

theorem link23_rel_tens (X : C.Obj) (f : Y ⟶ₒ Y') (g : Z ⟶ₒ Z') :
    (link23 X Y Z).relHom (link23 X Y' Z') (f ⊗ₕ g) ((X.id ⊗ₕ f) ⊗ₕ g) := by
  rw [link23, link23, AddFun.Link.relHom, AddFun.Link.relink_map, AddFun.root_map,
    tensLeft_map, Iso.symm_symm, ← assoc_nat]
  ext
  simp

theorem link13_rel_tens (Y : C.Obj) (f : X ⟶ₒ X') (g : Z ⟶ₒ Z') :
    (link13 X Y Z).relHom (link13 X' Y Z') (f ⊗ₕ g) ((f ⊗ₕ Y.id) ⊗ₕ g) := by
  rw [link13, link13, AddFun.Link.relHom, AddFun.Link.relink_map, (link23_rel_tens Y f g).eq,
    ← Hom.assoc, Iso.tens_hom, Hom.tens_comp_tens, braid_nat,
    Iso.tens_symm, Iso.tens_hom, Hom.tens_comp_tens]
  simp [Hom.assoc]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
