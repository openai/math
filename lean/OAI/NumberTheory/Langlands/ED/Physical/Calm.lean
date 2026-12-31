module

public import OAI.NumberTheory.Langlands.ED.Physical.Mild
public import OAI.NumberTheory.Langlands.ED.Section.Lift

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

open Section

lemma softly [Division.Laws] {C : Ac} [Abel C] {J : Deck d C} {D : Set (Width d)} {F : Frag (J.Pos D) R.B}
    (h : LinearSection s.target F)
    {A} (e : Diagram.IsoOn A (J.restrict F) D) (m : ∀ W ∈ D, Mild (A W)) {X}
    (p : J.Pos D X) : Mild (F X) := by
  induction p with
  | line hw =>
    exact (m _ hw).of_iso ((e.app hw).some.symm)
  | retract p i q r ih =>
    exact ih.ret _ _ (F.split (p.retract i q r) p r)
  | extension px pz t ix iz =>
    exact ix.seq iz (h.short px pz t)

end OAI.NumberTheory.Langlands.ED.Physical
