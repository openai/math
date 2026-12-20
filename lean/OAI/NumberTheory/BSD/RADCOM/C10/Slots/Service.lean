module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Provides
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.RoomLinear
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.ST.Full

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

class SlotTheory : Prop where
  provides [UPTheory]
    {W V : Coh} [W.Here] [W.Scaled] [V.Here] [W.Linear KB] [V.Linear KB]
    {Uj : Ultrafilter ℕ} [FreeUl Uj]
    {J : Joint Uj W V} [Shifted J]
    (δ : J.Const) [δ.toStrong.Here] [δ.toStrong.Linear KB]
    {G : QGroup} (hG : G.Full) {a : ℕ} (r : Room W G a)
    [r.Good] [r.Φ.Optimal]
    [r.limit.Law] [r.limit.CostLimit] [r.limit.Recovery] :
    r.limit.ProvidesSlots δ.toStrong r.Φ

end OAI.NumberTheory.BSD.RADCOM.C10
