module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Kit

/-!
# Two joint pencil laws used by executions

Only the slot-level pens matter here. We build them in RF for
price reasons.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
namespace Kit
variable [T.CoreBridge] (k : Kit T W P)

structure Frame (L : Arena T W P) (D : Finset Draw) : Prop where
  vertical : (L.v.vertical L.B L.w).PD L.v.y
  slot : (L.v.slot (legs D) L.B L.w).PD (fieldAxes L.v.y D)
  joint : (L.v.slot (legs D) L.B L.w).Joint
    (L.v.vertical L.B L.w) (W.marker T (legs D))
  field : (L.fieldPen D).Fine
  bench : (k.bench L D).Fine
  product : (k.bench L D).Product (L.fieldPen D) (k.testPen D)

class FrameLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] {k : Kit T W P} {L D} :
    k.Active L D → k.Frame L D

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
