module

public import OAI.NumberTheory.BSD.MRP.Bank
public import OAI.NumberTheory.BSD.Cat.Nary
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Assembling a bank

We work on the total object of a bank (the tensor product of all
left and right positions), simultaneously for all matchings of left to
right positions. Each matching presents this object as a tensor product
of pairs, via canonical structural isomorphism.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.MRP.Bank

open ShaFiniteness Stage Obj Equiv

variable {C : Stage} [C.Tensor] {ι : Type} [Finite ι] (B : Bank C ι)

/-- The total object. -/
@[implicit_reducible] def obj : C.Obj :=
  tensor B.left ⊗ₒ tensor B.right

lemma obj_pos [C.TensorVol] : 0 < B.obj.vol := by
  rw [obj, TensorVol.vol_tens]
  exact mul_pos (vol_tensor_pos B.left_pos) (vol_tensor_pos B.right_pos)

/-- Assembling pairs for a matching. -/
def join (π : Perm ι) : tensor (fun i => B.pair i (π i)) ≅ₒ B.obj :=
  (tensorTens B.left (fun i => B.right (π i))).trans
    ((Iso.refl _).tens (tensorEquiv π B.right))

/-- Assembling cuts from pairs. -/
def cut (π : Perm ι) (U : ∀ i, (B.pair i (π i)).Cut) : B.obj.Cut :=
  (B.join π).hom.map (Obj.Cut.tensor U)

end OAI.NumberTheory.BSD.MRP.Bank
