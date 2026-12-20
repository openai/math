module
public import OAI.NumberTheory.BSD.C07.Horiz.Unary
public import OAI.NumberTheory.BSD.Cat.NCyl

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C07

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) {η : Type} [Finite η]

/-- Tensor product of independent horizontal variables. -/
@[implicit_reducible]
def horizObj (c : η → ℚ) : A.Bundle :=
  AC.Bundle.tensor (fun i => Horiz.Z C (c i))

/-- Packet on one horizontal variable (cylinder); used with algebraic point labels. -/
def horizPkt (E : Geo) (c : η → ℚ) (i : η) (g : Pt) (r : ℝ) : (horizObj C c).Cutᵒᵈ :=
  OrderDual.toDual (Obj.cyl (fun j => (Horiz.Z C (c j)).fiber) i
    (OrderDual.ofDual (Horiz.pkt C E (c i) g r)))

end OAI.NumberTheory.BSD.C07
