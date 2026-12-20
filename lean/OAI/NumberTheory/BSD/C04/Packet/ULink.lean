module
public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C04.RF.Transport
public import OAI.NumberTheory.BSD.C04.Wall.UL

/-!
# Ultralimit links for packet systems

Such links are on the untrimmed system. In this file the links are
defined for possibly varying systems; preservation of validity will be
specialized further.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.RankCircuits.EC Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.PacketSys

variable [RFClosed] {ι : Type} [Finite ι] {J : Type*} {u : Ultrafilter J}
    {S : J → ArithSys} {T : ArithSys} {E : Geo}
    {P : AC.Transport u (fun j => (S j).A) T.A}
    (h : P.RFProps (fun j => (S j).goodEnv E) (T.goodEnv E))
    (X : ∀ j, PacketSys (S j) E ι)

/-- An ultralimit link. -/
@[ext] structure ULink (x : PacketSys T E ι) where
  link (A) : h.rf.Link (fun j => (X j).W A) (x.W A)
  rel_wall : WallAct.RelU link (fun j => (X j).D) x.D
  pkt (A B w v g d) : ((h.dlink (link A)).slot B w).fiber.relCut
    (fun j => ofDual ((X j).Y A B w v g d)) (ofDual (x.Y A B w v g d))

namespace ULink

variable {h X} {x : PacketSys T E ι} (l : ULink h X x)

abbrev dlink (A) := h.dlink (l.link A)

abbrev slot (A B w) := (l.dlink A).slot B w

theorem wall (p A C) :
    (l.link A).relHom (l.link C) (fun j => ((X j).D p).run A C) ((x.D p).run A C) :=
  (l.rel_wall p).run A C

theorem wall_slot (p A C B w) :
    (l.slot A B w).relHom (l.slot C B w)
      (fun j => (((X j).D p).run A C).rf.slot B w) (((x.D p).run A C).rf.slot B w) :=
  (h.dlink_relHom ..).mp (l.wall p A C) (.slot B w)

end ULink

theorem exists_ulink (hadm : ∀ A, h.rf.adm (fun j => (X j).W A)) :
    ∃ x : PacketSys T E ι, Nonempty (ULink h X x) := by
  let l (A) := h.rf.root (hadm A)
  exact ⟨{
    W := fun A => h.rf.obj (hadm A)
    D := WallAct.transport l (fun j => (X j).D)
    Y := fun A B w v g d => toDual (((h.dlink (l A)).slot B w).fiber.cut
      (fun j => ofDual ((X j).Y A B w v g d)))
  }, ⟨⟨l, WallAct.rel_transport _ _, fun _ _ _ _ _ _ => rfl⟩⟩⟩

variable {m : PktMode} {c K : ℝ}

theorem exists_ulink_of_base (hx : ∀ᶠ j in u, (X j).Base m c) :
    ∃ x : PacketSys T E ι, Nonempty (ULink h X x) :=
  exists_ulink h X fun A => ⟨_, hx.mono fun _ hj => (hj.vol A).le⟩

theorem exists_ulink_of_valid (hx : ∀ᶠ j in u, (X j).Valid m c K) :
    ∃ x : PacketSys T E ι, Nonempty (ULink h X x) :=
  exists_ulink_of_base h X (hx.mono fun _ hj => hj.toBase)

variable {h X}

theorem ULink.respects {x : PacketSys T E ι} (l : ULink h X x)
    {A C} {F : ∀ j, (X j).W A ⟶ₒ (X j).W C} {f}
    (hf : (l.link A).relHom (l.link C) F f)
    (hx : ∀ᶠ j in u, (X j).Respects (F j)) :
    x.Respects f := by
  intro B w v g d
  exact P.limit.le
    (((h.dlink_relHom ..).mp hf (.slot B w)).fiber.map (l.pkt A B w v g d))
    (l.pkt C B w v g d)
    (hx.mono fun _ hj => hj B w v g d)

end OAI.NumberTheory.BSD.PacketSys
