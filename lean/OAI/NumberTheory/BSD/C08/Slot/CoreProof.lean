module

public import OAI.NumberTheory.BSD.C08.Slot.Core
public import OAI.NumberTheory.BSD.Cat.Interchange
import OAI.NumberTheory.BSD.Cat.Wire
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# The slot calculus for rank tensor categories

Slots are identified by the internal swap. All the equations in the core
calculus hold at the level of swaps: draw two string diagrams, check that the
wires agree, use coherence.

There is a bootstrapping subtlety: to use `Slot.of` representatives throughout
we first need that composition and tensor respect the identification. The key
trick is to write the swap of a composite explicitly in terms of the two swaps,
on tensoring with the middle object. This uses faithfulness of tensoring with
a nonzero object.
-/

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open Obj

variable {C : Stage} [C.Tensor]
variable {X Y Z S T X' Y' : C.Obj}

/-- Shuffle `Y (X Z)` into `X (Y Z)`. -/
@[expose] public def shuffle (X Y Z : C.Obj) : Y ⊗ₒ X ⊗ₒ Z ≅ₒ X ⊗ₒ Y ⊗ₒ Z :=
  (assoc Y X Z).symm.trans (((braid Y X).tens (.refl _)).trans (assoc X Y Z))

/-- Swap the middle wire into the last via `q`, then swap the first
wire into the middle via `p`, then swap the middle and last via `q` again. -/
@[expose] public def nested (q : Slot Y Z) (p : Slot X Y) :
    X ⊗ₒ Y ⊗ₒ Z ⟶ₒ X ⊗ₒ Y ⊗ₒ Z :=
  X.id ⊗ₕ q.swap ∘ₒ (assoc X Y Z).hom ∘ₒ p.swap ⊗ₕ Z.id ∘ₒ
    (assoc X Y Z).symm.hom ∘ₒ X.id ⊗ₕ q.swap

private theorem swap_of_def (e : X ⊗ₒ S ≅ₒ Y) :
    (of e).swap = swapOf e := rfl

private theorem swap_comp_aux (f : Y ⊗ₒ T ≅ₒ Z) (e : X ⊗ₒ S ≅ₒ Y) :
    Y.id ⊗ₕ (of (compFac f e)).swap =
    (shuffle X Y Z).symm.hom ∘ₒ nested (of f) (of e) ∘ₒ (shuffle X Y Z).hom := by
  simp only [nested, shuffle, swap_of_def, compFac, swapOf]
  string_diagram

public theorem swap_comp (q : Slot Y Z) (p : Slot X Y) :
    Y.id ⊗ₕ (q.comp p).swap =
    (shuffle X Y Z).symm.hom ∘ₒ nested q p ∘ₒ (shuffle X Y Z).hom := by
  rw [comp, swap_comp_aux, of_fac, of_fac]

private theorem swap_tens_aux (e : X ⊗ₒ S ≅ₒ Y) (f : X' ⊗ₒ T ≅ₒ Y') :
    (of (tensFac e f)).swap =
    (interchange X X' Y Y').symm.hom ∘ₒ (of e).swap ⊗ₕ (of f).swap ∘ₒ
      (interchange X X' Y Y').hom := by
  simp only [swap_of_def, swapOf, tensFac, interchange]
  string_diagram

public theorem swap_tens (p : Slot X Y) (q : Slot X' Y') :
    (p.tens q).swap =
    (interchange X X' Y Y').symm.hom ∘ₒ p.swap ⊗ₕ q.swap ∘ₒ
      (interchange X X' Y Y').hom := by
  rw [tens, swap_tens_aux, of_fac, of_fac]

private theorem tens_of_aux (e : X ⊗ₒ S ≅ₒ Y) (f : X' ⊗ₒ T ≅ₒ Y') :
    (of e).tens (of f) = of (tensFac e f) :=
  swap_injective (by rw [swap_tens, swap_tens_aux])

public theorem swap_unit (p : Slot C.unit X) : p.swap = (C.unit ⊗ₒ X).id := by
  obtain ⟨_,_,rfl⟩ := p.rep
  rw [swap_of_def, swapOf]
  string_diagram

variable [C.TensorVol] [C.Strict]

private theorem comp_of_aux (f : Y ⊗ₒ T ≅ₒ Z) (e : X ⊗ₒ S ≅ₒ Y) :
    (of f).comp (of e) = of (compFac f e) := by
  apply swap_injective
  rcases Y.vol_nonneg.eq_or_lt with h | h
  · have hZ : (X ⊗ₒ Z).vol = 0 := by
      rw [TensorVol.vol_tens, ← f.vol_eq, TensorVol.vol_tens, ← h, zero_mul, mul_zero]
    have : Subsingleton (X ⊗ₒ Z) := Obj.vol_eq_zero.mp hZ
    exact Hom.ext fun _ => Subsingleton.elim ..
  · let := Y.scales_tensLeft.faithful h.ne'
    apply Y.tensLeft.injective_map
    change Y.id ⊗ₕ _ = Y.id ⊗ₕ _
    rw [swap_comp, swap_comp_aux]

public theorem swap_lr (p : Slot (X ⊗ₒ Y) Z) :
    p.swap = (assoc X Y Z).symm.hom ∘ₒ X.id ⊗ₕ (p.comp (right X Y)).swap ∘ₒ
      (shuffle X Y Z).hom ∘ₒ Y.id ⊗ₕ (p.comp (left X Y)).swap ∘ₒ
      (shuffle X Y Z).symm.hom ∘ₒ (assoc X Y Z).hom := by
  obtain ⟨_,_,rfl⟩ := p.rep
  rw [left, right, comp_of_aux, comp_of_aux]
  simp only [shuffle, compFac, swap_of_def, swapOf]
  string_diagram

private theorem ext_lr_aux {p q : Slot (X ⊗ₒ Y) Z}
    (h : p.comp (left X Y) = q.comp (left X Y))
    (h' : p.comp (right X Y) = q.comp (right X Y)) : p = q :=
  swap_injective (by rw [swap_lr p, swap_lr q, h, h'])

omit [C.TensorVol] [C.Strict] in
private theorem ext_unit_aux (p q : Slot C.unit X) : p = q :=
  swap_injective (by rw [swap_unit, swap_unit])

public instance core : Core C := by
  constructor
  case comp_of => exact comp_of_aux
  case tens_of => exact tens_of_aux
  case ext_lr => exact ext_lr_aux
  case ext_unit => exact ext_unit_aux
  all_goals
    intros
    repeat' rcases rep ‹Slot _ _› with ⟨_,_,rfl⟩
    apply swap_injective
    simp only [id, iso, left, right, comp_of_aux, tens_of_aux]
    simp only [compFac, tensFac, swap_of_def, swapOf]
    string_diagram

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
