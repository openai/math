module

public import OAI.NumberTheory.Langlands.RelA
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Mapping linear relations by additive functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AF

variable {C D : Ac} [Abel C] [Abel D] {X Y : C}

/-- Image of a relation, via its subobject. -/
def relMap (F : AF C D) (R : RelA X Y) : RelA (F X) (F Y) :=
  .ofSb ((F.bipIso X Y).hom.push (F.sub R.sb))

theorem sb_relMap (F : AF C D) (R : RelA X Y) :
    (F.relMap R).sb = (F.bipIso X Y).hom.push (F.sub R.sb) := RelA.sb_ofSb _

end OAI.NumberTheory.Langlands.AF
