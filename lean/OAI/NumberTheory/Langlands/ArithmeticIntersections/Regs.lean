module

public import OAI.NumberTheory.Langlands.ArithRows
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.RowCore

/-!
# Registers

Strong symmetric monoidal assignment of neutral bundles as in Paper 1,
`realization:RP:lift` and `realization:physical-states`.

Use `r.row X`, `r.iso g`, `r.unitIso`, `r.mulIso X Y` via `r.toSGFun`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped SG

set_option linter.checkUnivs false in
structure Regs (Γ : SG) (R : Arith) extends SGFun Γ (Row.core R.B) where
  neutral (X) : (toSGFun.row X).bdl.Neutral
  dim (X) : (toSGFun.row X).dim = 1

namespace Regs

variable {Γ : SG} {Δ : SG} {R : Arith}
  (r : Regs Γ R) (F : SGFun Δ Γ)

@[instance_reducible]
def pull : Regs Δ R where
  toSGFun := F.seq r.toSGFun
  neutral X := r.neutral (F X)
  dim X := r.dim (F X)

theorem row_pull (X) : (r.pull F).row X = r.row (F X) := rfl

theorem iso_pull {X Y} (g : GA X Y) :
    (r.pull F).iso g = r.iso (F.map g) := rfl

theorem unitIso_pull :
    (r.pull F).unitIso = r.unitIso.trans (r.iso F.unit) := rfl

theorem mulIso_pull (X Y) :
    (r.pull F).mulIso X Y = (r.mulIso (F X) (F Y)).trans (r.iso (F.mul X Y)) := rfl

end Regs
end OAI.NumberTheory.Langlands.ArithmeticIntersections
