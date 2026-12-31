module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Canopy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Average

/-!
# Averaging trials; claim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

class TrialAverage : Prop where
  avg [LMS.RevalueAPI.{0}] {B : Base} [Full B.R] {T : PlaceTower}
    {m : Marking B} (hm : m.Canopy) {p : Nat.Primes} {F : GField} {ι : F →+* Cp p}
    {r : Request F} {a ε} {J : Type} {x : J → Hub B.R} {d : Avg B.R J} :
    d.Valid → (∀ j, Offers m T ι r ((x j).target p r) a ε) →
    Offers m T ι r ((d.hub x).target p r) a ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
