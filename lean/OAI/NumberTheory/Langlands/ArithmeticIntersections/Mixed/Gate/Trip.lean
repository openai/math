module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Task

/-!
# A stair trial with switch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}

structure Trip (z : Stage B T k) (p : Nat.Primes) (F : GField) where
  q : Task p F
  le : F ≤ T.K k
  V : z.o.Width
  stair : q.plan.Stair le z.m V
  key : Switch z.D.screen z.d.frame p V

namespace Trip

variable {z : Stage B T k} {p : Nat.Primes} {F : GField} (s : Trip z p F)

structure Valid : Prop where
  stage : z.Valid
  task : s.q.Valid z.W.w
  width : s.V.w = z.W.w
  pure : s.V.Pure p

end Trip
end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
