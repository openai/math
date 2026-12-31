module

public import OAI.NumberTheory.Langlands.AcBasic

/-! Composition rules for images of isomorphisms. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} (F : AF C D) {X Y Z : C}

theorem iso_trans (e : IsoA X Y) (d : IsoA Y Z) :
    F.iso (e.trans d) = (F.iso e).trans (F.iso d) :=
  IsoA.ext (F.map_seq ..)

theorem iso_refl (X : C) :
    F.iso (.refl X) = .refl (F X) := IsoA.ext (F.map_aid _)

theorem iso_symm (e : IsoA X Y) :
    F.iso e.symm = (F.iso e).symm := rfl

end OAI.NumberTheory.Langlands.AF
