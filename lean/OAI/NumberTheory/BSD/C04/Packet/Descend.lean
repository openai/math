module

public import OAI.NumberTheory.BSD.C04.Packet.Descent
public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Link
public import OAI.NumberTheory.BSD.C07.Persistence.Plus
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C07.Persistence.Packet.Map
import OAI.NumberTheory.BSD.C04.RF.Reflect
import OAI.NumberTheory.BSD.Cat.AddEquivalence

/-!
# Descending packet systems to trim

We descend the RF objects, walls, and markers by the equivalence
on restriction families. Descend the packets by goodness (no generic
fullness needed). Apply reflection of the validity conditions. -/

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.RankCircuits.EC OrderDual

namespace OAI.NumberTheory.BSD.PacketSys
section

variable [RFClosed] {S T : ArithSys} (e : S.Ext T) [e.F.C.Full] [e.F.C.EssSurj]
  {E : Geo} {ι : Type} [Finite ι] {m : PktMode} {c K : ℝ}
  {x : PacketSys T E ι}

theorem exists_lift (hx : x.Base m c)
    (s : e.F.RFAction (S.goodEnv E) (T.goodEnv E))
    [s.rf.EssSurj] :
    ∃ (X : PacketSys S E ι) (l : (e.plus.map E).DPLink X x),
      (∀ A B w v g t, (X.slot A B w).DGood (X.Y A B w v g t)) ∧
      (∀ {κ : Type} [Finite κ] {M : MarkAlg} {inc : Herm κ ℚ →+ Herm ι ℚ}
        (μ : MarkerAct M inc x.W), ∃ m, l.Mark m μ) := by
  let W (A) := s.rf.inverse.obj (x.W A)
  let d (A) := s.dlink (s.rf.counitLink (x.W A))
  choose Y hY using fun A B w v g t =>
    ((d A).slot B w).exists_good (hx.good A B w v g t)
  let X : PacketSys S E ι :=
    ⟨W, x.D.proj s.rf.inverse, fun A B w v g t => toDual (Y A B w v g t)⟩
  have rel {A C} (f : x.W A ⟶ₒ x.W C) :
      (d A).relHom (d C) (s.rf.inverse.map f).rf f.rf :=
    (s.dlink_relHom ..).mp (s.rf.rel_inverse f)
  let l : (e.plus.map E).DPLink X x :=
    ⟨d, fun _ _ _ => rel _, fun _ _ _ _ _ _ => (hY ..).1⟩
  exact ⟨X, l, fun _ _ _ _ _ _ => (hY ..).2,
    fun μ => ⟨μ.proj s.rf.inverse, fun _ _ _ => rel _⟩⟩

/-- Along equivalences on coherent stages, descend the system with a link.
The same lift works for all valid actions. -/
public theorem exists_descend [SlotAPI] [Horiz.PktAPI] (hx : x.Valid m c K) :
    ∃ (X : PacketSys S E ι) (l : (e.plus.map E).DPLink X x),
      X.Valid m c K ∧
      ∀ {κ : Type} [Finite κ] {M : MarkAlg} {inc : Herm κ ℚ →+ Herm ι ℚ}
        {μ : MarkerAct M inc x.W}, x.MarkValid μ → ∃ ν, l.Mark ν μ ∧ X.MarkValid ν := by
  have hp := e.rfProps E
  have := hp.action.essSurj hp one_ne_zero
  obtain ⟨X, l, hg, hm⟩ := exists_lift e hx.toBase hp.action
  refine ⟨X, l, l.reflect_valid hx hg, ?_⟩
  intro κ _ M inc μ hμ
  obtain ⟨ν, hν⟩ := hm μ
  exact ⟨ν, hν, l.reflect_markValid hν hμ⟩

end

public theorem descent [SlotAPI] [Horiz.PktAPI] : Descent where
  descend e := fun hx => by
    obtain ⟨X, _, hX, hm⟩ := exists_descend e hx
    exact ⟨X, hX, fun h => (hm h).imp (fun _ => And.right)⟩

end OAI.NumberTheory.BSD.PacketSys
