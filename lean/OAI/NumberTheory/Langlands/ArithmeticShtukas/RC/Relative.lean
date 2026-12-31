module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Power
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.FiniteLaw

/-! Relative (single active axis) setup for finite placement law. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
open ArithmeticIntersections FundamentalCurve Filter

variable [Serre.Available.{0}] {D : Base} [D.R.NeutralTensor] {T : Tower D}
  {L : Type}

structure Room (m : T.unary.Model) (U : UFrame L) where
  A : Ac.{0}
  B : Ac.{0}
  E : Ac.{0}
  [ta : Tensor A]
  [aa : Abel A]
  [ma : Measured A]
  [la : TensorMeasured A]
  [tb : Tensor B]
  [ab : Abel B]
  [mb : Measured B]
  [lb : TensorMeasured B]
  [te : Tensor E]
  [ae : Abel E]
  [me : Measured E]
  [le : TensorMeasured E]
  a : TFun D.R.N A
  b : TFun D.R.N B
  e : TFun D.R.N E
  stage : Stage a m.wire b
  power : Power stage
  v : WireSquare b e
  u : WireSquare (m.diagonal U) e
  coherent : (stage.low.seq v).cut = ((m.diagonalSquare U).seq u).cut
  externalA : (stage.act.emb.seq v.emb).External
  externalU : u.emb.External
  net : e.wireSys.Sub
  net_closed : net.AttainClosed
  net_le : net ≤ (stage.act.seq v).cut.range
  catches (z : L → T.Z) (hz : Tendsto (fun i => (z i).1.toAdd) U.f atBot)
      {X} (p : T.unary.pred X) :
    net.mem (u.cut ((m.diagonalUL U).cls (fun i => T.D.action.act (z i) p)))

namespace Room
attribute [instance] ta aa ma la tb ab mb lb te ae me le
end Room

class RelativeAPI : Prop where
  exists_room [Serre.Available.{0}] {D : Base} [D.Valid] [D.R.NeutralTensor]
    {T : Tower D} [T.Valid] {L : Type}
    (m : T.unary.Model) (U : UFrame L) [U.CI] :
    Nonempty (Room m U)

/-- Separate core inputs from the base battery and products geometry.
`tight` means that no new cuts arise for the empty axis product. -/
class Seats (T : Tower D) : Prop where
  inter : CountableInterFilter (batteryFilter (len D.R.N))
  slot {J : Type} [Finite J] (k : (T.prod J).Model) : Slot k.wire
  tight {J : Type} [Finite J] [IsEmpty J] (k : (T.prod J).Model) {X} :
    Function.Surjective (k.wire.sub (X := X))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
