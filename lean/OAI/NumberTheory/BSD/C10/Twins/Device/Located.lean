module

public import OAI.NumberTheory.BSD.Central.Nearest.Def
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

/-!
# Defect criterion via maximizers

The application: `g` links an outer clear object (low stage) to
an ambient generic one. Ambient defect `δ` is distance to the
potentially larger set of clears from an intermediate stage.
The pressure on penalties from the source is achieved on targets
where the two defects agree.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR ShaFiniteness Stage

variable {A B : Stage} [B.Full] {F : AddFun A B}
variable {X : A.Obj} {Y : B.Obj}

def Located (g : F.Link X Y) (δ : Y.Cut → ℝ) (D : Degree Y.Cut) : Prop :=
  ∀ (t : ℝ) (p : Penalty X.Cut), ∃ U, D.reg U ∧ δ U = g.defect U ∧
    D.d U + t * len U - (p.push g.cut).cost U = D.pressure t (p.push g.cut)

end OAI.NumberTheory.BSD.C10
