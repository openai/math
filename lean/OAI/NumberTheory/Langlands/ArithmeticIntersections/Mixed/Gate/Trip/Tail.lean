module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.DryAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Eval

/-!
# Tail vanishing criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip
open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField} {s : Trip z p F}

open Filter _root_.Topology

def Tail (s : Trip z p F) : Prop :=
  ∀ ⦃v⦄, s.Matches v → ∀ ⦃e : (B.prime p).Eval⦄,
    e.Picks (B.place (T.K k) (.finite v.val)) →
    ∀ (w : (z.r.prime p).Sample e) ⦃j g y t⦄, s.Touch j g y t →
      Tendsto (fun a => gap 0 (s.dryAt a.1 a.2 y t)) w.V.f (𝓝 0)

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
