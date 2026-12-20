module

public import OAI.NumberTheory.BSD.C03.Coord.Defs
public import OAI.NumberTheory.BSD.C07.Horiz.JetDefs

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Horiz
variable {A : AC} [A.Tensor]

/-- Unary horizontal bundle in width `w`. -/
@[expose, implicit_reducible] def Z {Ω : Amb} (C : A.Coord Ω) (w : ℚ) : A.Bundle :=
  C.obj (unarySpace w)

open Classical in
/-- Unary horizontal packet of jet depth `r` at point `P`, in width `w`.
Used on algebraic points, typically dyadic torsion. -/
def pkt (C : A.Coord ⊤) (E : Geo) (w : ℚ) (P : Pt) (r : ℝ) : (Z C w).Cutᵒᵈ :=
  if hP : P ∈ Algebraic E then
    OrderDual.toDual (C.map (jet E w (exists_defined hP).choose P ⟨2, Nat.prime_two⟩ r)).ker
  else ⊥

theorem pkt_init (C : A.Coord ⊤) {E : Geo} (w : ℚ) {P : Pt} (hP : P ∈ Algebraic E) (r : ℝ) :
    pkt C E w P r = OrderDual.toDual
      (C.map (jet E w (exists_defined hP).choose P ⟨2, Nat.prime_two⟩ r)).ker := by
  rw [pkt, dite_eq_left hP]

end OAI.NumberTheory.BSD.Horiz
