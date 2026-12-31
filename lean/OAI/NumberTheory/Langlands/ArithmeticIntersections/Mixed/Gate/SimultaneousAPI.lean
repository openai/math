module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial

/-!
# Dock target: all stair trials available on one marking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

open Arith First

def Stage.Live [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
    (z : Stage B T k) (ink : Marking B) : Prop :=
  ∀ {p F} (s : Trip z p F), s.Valid →
    Offers ink T s.q.ι s.q.r (z.hub.taper p s.q.r s.q.u) s.q.a 0

class API : Prop where
  live [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
    {z : Stage B T k} (hz : z.Valid) {m n : Marking B}
    (joint : Marking.Joint (z.D.marking ⊔ m)) (lift : Marking.Lifts z.r (fun _ => m) n) :
    ∃ ink, Marking.Joint ink ∧ n ≤ ink ∧ z.Live ink

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
