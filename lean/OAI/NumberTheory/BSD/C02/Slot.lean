module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Prod

/-!
# Finite row shapes

`Slot` is an explicit type, nonempty with a Fintype. `Row I` is a family over `I`.
In row constructions we use sums for grading/direct sums and products for tensor products.
Shape changes are isomorphisms, not equality casts. `Row.Iso A B` is just
`∀ i, A i ≃ B i`. Even for an ultrafilter-indexed construction we can retain everywhere
isos. All `Row` isos below are abbreviations based on Mathlib `Equiv` isos.

Based in part on the bundled pattern of `OAI.NumberTheory.HeckeWeil.G.Slots` (HeckeWeil/G/Copies.lean).
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C02

structure Slot where
  carrier : Type
  [fin : Fintype carrier]
  [ne : Nonempty carrier]

attribute [instance] Slot.fin Slot.ne

instance : CoeSort Slot Type := ⟨Slot.carrier⟩

namespace Slot

abbrev of (α : Type) [Fintype α] [Nonempty α] : Slot := ⟨α⟩
abbrev one : Slot := .of Unit
abbrev sum (X Y : Slot) : Slot := .of (X ⊕ Y)
abbrev prod (X Y : Slot) : Slot := .of (X × Y)

instance : One Slot := ⟨one⟩
instance instAdd : Add Slot := ⟨sum⟩
instance instMul : Mul Slot := ⟨prod⟩

theorem coe_one : ↥(1 : Slot) = Unit := rfl
theorem coe_add (X Y : Slot) : ↥(X + Y) = (X ⊕ Y) := rfl
theorem coe_mul (X Y : Slot) : ↥(X * Y) = (X × Y) := rfl

@[simp] theorem card_one : Fintype.card (1 : Slot) = 1 := Fintype.card_unit
@[simp] theorem card_add (X Y : Slot) : Fintype.card (X + Y) = Fintype.card X + Fintype.card Y :=
  Fintype.card_sum
@[simp] theorem card_mul (X Y : Slot) : Fintype.card (X * Y) = Fintype.card X * Fintype.card Y :=
  Fintype.card_prod _ _

end Slot

universe u
abbrev Row (I : Type u) := I → Slot

namespace Row

variable {I : Type u}

abbrev Iso (A B : Row I) := (i : I) → A i ≃ B i

variable (A B C D : Row I)

abbrev Iso.refl : Iso A A := fun _ => Equiv.refl _
abbrev Iso.symm {A B : Row I} (e : Iso A B) : Iso B A := fun i => (e i).symm
abbrev Iso.trans {A B C : Row I} (e : Iso A B) (f : Iso B C) : Iso A C :=
  fun i => (e i).trans (f i)
abbrev Iso.sum {A B C D : Row I} (e : Iso A B) (f : Iso C D) : Iso (A+C) (B+D) :=
  fun i => Equiv.sumCongr (e i) (f i)
abbrev Iso.prod {A B C D : Row I} (e : Iso A B) (f : Iso C D) : Iso (A*C) (B*D) :=
  fun i => Equiv.prodCongr (e i) (f i)

abbrev sumComm : Iso (A+B) (B+A) := fun _ => Equiv.sumComm _ _
abbrev sumAssoc : Iso (A+B+C) (A+(B+C)) := fun _ => Equiv.sumAssoc _ _ _

abbrev prodComm : Iso (A*B) (B*A) := fun _ => Equiv.prodComm _ _
abbrev prodAssoc : Iso (A*B*C) (A*(B*C)) := fun _ => Equiv.prodAssoc _ _ _
abbrev unitProd : Iso (1*A) A := fun _ => Equiv.punitProd _
abbrev prodUnit : Iso (A*1) A := fun _ => Equiv.prodPUnit _

abbrev sumProd : Iso ((A+B)*C) (A*C+B*C) := fun _ => Equiv.sumProdDistrib _ _ _
abbrev prodSum : Iso (A*(B+C)) (A*B+A*C) := fun _ => Equiv.prodSumDistrib _ _ _

end Row
end OAI.NumberTheory.BSD.C02
