module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.PhysProto
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! # Carrying and publishing proto-physical payloads -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

class Retain : Prop where
  /-- Finish selection of a proto-physical payload. -/
  publish {B : Base} [HaveSun] [B.Valid] {T : PlaceTower} {u : Basis}
    (P : PhysProto B T u) (h : P.Valid) :
    ∃ Q : Physical B T, Q.Valid ∧ Q.marking = P.marking
  /-- Retain across a relay, on a fixed tower. -/
  carry [HaveSun] {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, (A i).Regular] [∀ i, Full (A i).R] [B.Regular] [Full B.R]
    {T : PlaceTower} {u : Basis}
    (r : Base.Relay U A B) (P : ∀ i, PhysProto (A i) T u)
    (h : ∀ i, (P i).Valid) :
    ∃ Q : PhysProto B T u, Q.Valid ∧
      Marking.Lifts r (fun i => (P i).marking) Q.marking

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
