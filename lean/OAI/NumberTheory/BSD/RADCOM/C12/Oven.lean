module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.C12.Coker
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs

/-!
# Oven: retention of diagrams

Abstract criterion on parameterized pencils, for preserving diagrams
through the operations used for quaternionic synthesis.

`O.Heat` additionally requires acceptance of the test families.
`O.Stable s` requires degree invariance upon varying the parameter on
the unit locus of s.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12
open scoped Quaternion

structure Oven (T : Tower) (D : Coh) (Z : Type 1) where
  Kept : (Z → Pen T D.C) → Prop

namespace Oven

variable {T : Tower} {D : Coh} {Z : Type 1}
variable (O : Oven T D Z)

class Laws [D.C.Linear KB] [One Z] : Prop where
  supp {F} : O.Kept F → ∀ z, (F z).supp = (F 1).supp
  dom {F} : O.Kept F → ∀ z, (F z).dom = (F 1).dom
  iso {F G} : O.Kept F → (∀ z, (G z).supp = (F z).supp) →
    (∀ z, (G z).dom = (F z).dom) → (∀ z, ∃ f, (F z).Iso (G z) f) → O.Kept G
  pull {F s P b} : O.Kept F → QMat.Allowed P →
    O.Kept (fun z => (F z).pull s P b)
  ren {F s f} : O.Kept F → (∀ i ∈ s, color (f i) = color i) →
    O.Kept (fun z => (F z).ren s f)
  slice {F s b} : O.Kept F → O.Kept (fun z => (F z).slice s b)
  prod {F G} : O.Kept F → O.Kept G →
    (∀ z, (F z).Sound D.Bundle) → (∀ z, (G z).Sound D.Bundle) →
    Disjoint (F 1).supp (G 1).supp →
    O.Kept (fun z => (F z).prod (G z))
  coker {F G d s} : O.Kept F →
    (∀ z, (F z).Sound D.Bundle) → (∀ z, (G z).Family) →
    (∀ z, (G z).CokerOf (F z) d s) → O.Kept G

namespace Kept
export Laws (supp dom iso pull ren slice prod coker)
end Kept

structure Heat (Y : Tests T D.C) : Prop where
  kept {S} : Eul.Batch S → O.Kept (fun _ => Y S)

structure Stable [One Z] (s : Z → ℍ) : Prop where
  deg {F z u} : O.Kept F → ‖s z‖ = 1 → u ∈ (F 1).dom →
    D.d ((F z).obj u) = D.d ((F 1).obj u)

end Oven
end OAI.NumberTheory.BSD.RADCOM.C12
