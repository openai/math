module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Paired
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailTicket
public import OAI.NumberTheory.Langlands.BlochKato.Descent.ShelfFull
public import OAI.NumberTheory.Langlands.BlochKato.World.PoiseLaw

/-!
# Voucher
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

namespace Sail

variable {b : W.Booth T} {i : Bool} {S : b.Sail i}
  {P Q : Chart (C.G k) Early}

open PairProbe _root_.Filter _root_.Topology

variable {ι : Type} [Fintype ι]

variable [LMS.CompletionTheory.{0}] [Fintype T.Bad]

omit [HaveMarker] [Fintype T.Bad] in
theorem fresh_batch {α : Type} [Countable α] (z : α → W.Basket T) :
    ∀ᶠ Q in Pack.outward, ∀ j p, Apart (z j p) Q.wire := by
  choose u l t using fun j p => Mega.Ref.supported (z j p)
  filter_upwards [Pack.fresh_outward
    (Local.iUnion_countable (fun j => Local.iUnion_countable (l j)))] with Q q
  exact fun j p => apart_wire.mpr ⟨_,l j p,t j p,
    fun h => q (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨p,h⟩⟩)⟩

variable [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]
  [W.stage.slots.ArrowLaws]

variable [b.F.Sound] [BasicAPI] [AxisAPI]
  [LMS.JTheory.{0}] [Mega.HaveCross] [E.Regular]
  (law : Motif.Law W.stage 0) (sh : b.ShadowLaw)

include law sh

theorem run_poise (z : W.Basket T) (p : S.Ok P) (q : S.Ok Q)
    (d : ∀ j, Apart (z j) P.wire) (e : ∀ j, Apart (z j) Q.wire) :
    W.poise z (S.sail P) = W.poise z (S.sail Q) :=
  Finset.sum_congr rfl fun j _ => run_tip law sh p q (d j) (e j)

namespace Manifest

variable [W.slots.DivisorAlgebra] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  (h : Heat W.Ext) (mtr : (b.cart h).Meter)
variable {x : Cloth (C.G k) W.Ext ι} {Y : Trayful b.F (!i)}
  (sM : S.Manifest x Y)

include mtr sM

theorem redeem {v : Shelf b.F i} {z} (g : b.Paired i v z) (p : S.Ok P)
    (d : ∀ j, Apart (z j) P.wire) :
    x.bill (b.cart h) (post v Y.notes) =
      x.bill (b.cart h) (post 0 Y.notes) + W.poise z (S.sail P) := by
  obtain ⟨f,t,l,r⟩ := g.approx
  obtain ⟨Q,q,e,o⟩ := (S.outward_ok.and
    ((fresh_batch (fun _ : Unit => z)).and
      (fresh_batch (fun n j => (f n j).z)))).exists
  rw [run_poise law sh z p q d (e ())]
  have h₁ := Cloth.tendsto_bill mtr sM.cloth l tendsto_const_nhds
    (Eventually.of_forall fun n => Trayful.full (fun j => (f n j).cup))
    (Eventually.of_forall fun _ => Y.full)
  have h₂ := (((W.continuous_poise (S.sail Q.chart)).tendsto _).comp r).const_add
    (x.bill (b.cart h) (post 0 Y.notes))
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  rw [sM.rides h mtr law sh (f n) q (o n)]
  simp [poise]

end Manifest
end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
