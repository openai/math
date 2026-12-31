module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.DAG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.HelpersProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Theorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Loop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Move
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Simple
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Wire

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

public theorem dagTheorem : DAGTheorem := Network.theoremNetwork

namespace Construct
open OC

variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N : Type}
variable (e : Env s F N R g)

theorem bridge [Nontrivial N] : Bridge e.q e.p e.I e.reader where
  readerLaw := {
    congr h k := e.read_congr h k
    unit := e.read_one
    zero T := e.read_zero T
    tensor := e.read_tensor
    pull := e.read_pull
    push := e.read_push
    feedback := e.read_feedback
    thin := e.thin
    instant := e.read_instant
    wire := e.wire
    finite h bg := e.read_lt_top bg h
    convex w _ _ _ nn one x y z h k :=
      e.eval_blend (e.read_blend (w := ⟨w,nn,one⟩) x y z h k)
    sum := e.read_sum
    face := e.read_face }
  blends := ⟨fun w _ _ _ x y z h => e.read_blend (w := w) x y z h⟩
  read_tag := e.read_tag
  read_vertical t := e.read_vert t
  read_slots A B := e.read_slots A B
  legal X Y _ _ _ h := e.legal (.self X) (.self Y) h

end Construct

public theorem bridgeTheorem : BridgeTheorem where
  exists_reader q _ _ book compat := ⟨_,Construct.bridge ⟨q,_,_,compat,book⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
