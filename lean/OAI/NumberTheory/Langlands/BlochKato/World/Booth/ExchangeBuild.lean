module

public import OAI.NumberTheory.Langlands.BlochKato.World.Exchange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Cross
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Voucher

/-!
# D6 construction of the exchange
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [BasicAPI]

variable {b : W.Booth T} [b.F.Sound] [AxisAPI] [Fintype T.Bad] {h : Heat W.Ext}
  [W.slots.DivisorAlgebra] [W.slots.DetectionLaws]
  [W.stage.slots.DetectionLaws] [W.stage.slots.ArrowLaws]
  [LMS.JTheory.{0}] [Mega.HaveCross] [E.Regular] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  (m : (b.cart h).Meter) (law : Motif.Law W.stage 0) (o : b.Orchard h)
include m law o

private theorem tender {i} {H : b.Keel (!i)} {Y} (c : H.Carries Y) :
    b.Tender h i H Y.notes where
  full := Y.full
  redeem := by
    rintro S _ _ x a l rfl v z p Q q d
    have t : S.Manifest x Y := ⟨a,l,c⟩
    rw [t.redeem law o.lit.shadow h m p q d, (t.base h m law q).2, Sail.bid]
    abel

theorem make_exchange : b.Exchange h where
  orchard := o
  meter := m
  motif := law
  across z _ _ p q a d := by
    rw [Sail.bid,Sail.bid,Sail.run_poise law o.lit.shadow z p q a d]
    linarith only [Sail.run_fee law p q]
  zero i := by
    rw [← b.emptyTray_notes]
    refine tender m law o ?_
    intro L
    simp only [Keel.blank_model,emptyTray_model]
    exact ⟨fun l => ⟨l,fun _ => l⟩,And.left⟩
  liquid {i y z} g := by
    obtain ⟨f,_,t,_⟩ := g.approx
    let Y (n) : Trayful b.F (!i) := fun p => (f n p).cup
    choose H h using fun n => Keel.bundle (Y n) (fun p => ⟨(f n p).keel,rfl⟩)
    exact ⟨H,fun n => (Y n).notes,t,fun n => tender m law o (h n)⟩

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
