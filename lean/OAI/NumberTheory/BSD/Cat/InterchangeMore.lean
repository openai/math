module

public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Link

/-!
# Middle-four interchange: symmetry and naturality
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor]

@[simp] theorem interchange_symm (X Y Z T : C.Obj) :
    (interchange X Y Z T).symm = interchange X Z Y T := by
  simp [interchange, Iso.trans_assoc]

theorem interchange_sq {X Y Z T X' Y' Z' T' : C.Obj}
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') (k : T ⟶ₒ T') :
    Sq (interchange X Y Z T).hom (interchange X' Y' Z' T').hom
      ((f ⊗ₕ g) ⊗ₕ h ⊗ₕ k) ((f ⊗ₕ h) ⊗ₕ g ⊗ₕ k) := by
  have mid := (assoc_sq g h k).vinv.vert
    (((braid_sq g h).tens (.vid k)).vert (assoc_sq h g k))
  have w := (assoc_sq f g (h ⊗ₕ k)).vert
    (((Sq.vid f).tens mid).vert (assoc_sq f h (g ⊗ₕ k)).vinv)
  exact w

theorem interchange_nat {X Y Z T X' Y' Z' T' : C.Obj}
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') (k : T ⟶ₒ T') :
    (interchange X' Y' Z' T').hom ∘ₒ (f ⊗ₕ g) ⊗ₕ h ⊗ₕ k =
      (f ⊗ₕ h) ⊗ₕ g ⊗ₕ k ∘ₒ (interchange X Y Z T).hom :=
  (interchange_sq f g h k).w

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

@[xfer] theorem rel_interchange
    {C D : Stage} [C.Tensor] [D.Tensor] {F : AddFun C D} [F.Monoidal]
    {X Y Z T : C.Obj} {x y z t : D.Obj}
    (a : F.Link X x) (b : F.Link Y y) (c : F.Link Z z) (d : F.Link T t) :
    ((a.tens b).tens (c.tens d)).relIso ((a.tens c).tens (b.tens d))
      (X.interchange Y Z T) (x.interchange y z t) := by
  have mid := (b.rel_assoc c d).symm.trans
    (((b.rel_braid c).tens d.rel_refl).trans (c.rel_assoc b d))
  have h := (a.rel_assoc b (c.tens d)).trans
    ((a.rel_refl.tens mid).trans (a.rel_assoc c (b.tens d)).symm)
  exact h

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
