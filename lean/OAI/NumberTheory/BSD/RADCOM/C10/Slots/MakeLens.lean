module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Lens
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Outer
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.ST.Full

/-! Deterministic lens from query realizations. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

class MakeLens : Prop where
  make [UPTheory]
    {W V D : Coh} [W.Here] [W.Scaled] [V.Here] [D.Here]
    {Uj : Ultrafilter ℕ} [FreeUl Uj]
    {J : Joint Uj W V} [Shifted J]
    (δ : J.Const) [δ.toStrong.Here]
    {G : QGroup} (hG : G.Full) {a : ℕ} (r : Room W G a)
    [r.Good] [r.Φ.Optimal] [r.limit.Law]
    {L : Joint NW.ul V D} [Shifted L]
    (o : Outer δ.toStrong L) (N : Rig δ.toStrong L r.Φ) :
    Nonempty (Lens (s := r.limit) (Φ := o.g) o.realize N)

end OAI.NumberTheory.BSD.RADCOM.C10
