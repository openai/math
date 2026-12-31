module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Convoy
import OAI.NumberTheory.Langlands.BlochKato.Motif.SlotCap
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Cross
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.VoyageTest
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.VoyageLsc

/-!
# Packaging voyage laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Analysis.Langlands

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
variable [Fintype T.Bad] {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T

open Convolution

omit [LMS.CompletionTheory] [BasicAPI] [Fintype T.Bad] in
private theorem compact (x : b.Sail i) : x.m.mean.Compact := by
  unfold Motif.mean Motif.Lane.mean
  refine Finset.sum_induction _ _ (fun _ _ => Age.Compact.add) Age.Compact.zero (fun j _ =>
    Finset.sum_induction _ _ (fun _ _ => Age.Compact.add) Age.Compact.zero (fun k _ => ?_))
  exact (x.requests.fits.age_compact j k).smul _

variable [b.F.Sound] [AxisAPI] {h : Heat W.Ext} (e : b.Exchange h)
include e
variable [E.Regular] [Mega.HaveCross] [LMS.JTheory.{0}]
    [W.stage.slots.DivisorAlgebra] [Convolution.Theory]

theorem convoy : b.Convoy h where
  toExchange := e
  sealedAt {i x y z} s {L R} a d := by
    unfold Seal
    simp only [Sail.revenue, s.mean, sub_sub_cancel]
    exact ⟨compact x,compact y,s.tested e a d,s.lsc e _ _⟩
  passive := by
    intro i S u l d L R a r
    obtain ⟨P,n,m,_⟩ := pack_round (S.near.union l) S.nonneg
    let Q : Chart (C.G k) Early := P.chart
    have q : S.Ok Q := ⟨fun j => n (.inl j),by simpa [Q]⟩
    have dis : Disjoint (insert Q.wire S.u) u :=
      Set.disjoint_insert_left.mpr ⟨fun j => n (.inr j),d⟩
    have h : W.poise (L.tensor R) (S.sail Q) = W.poise L (S.sail Q) := by
      refine Finset.sum_congr rfl fun j _ =>
        W.tip_pair _ (Sail.finite e.motif q).ne ?_
      exact ⟨_,_, S.near.insert _,l, ((a j).mono (Set.subset_insert _ _)).prod (Sail.supports q),
        r j,dis⟩
    rw [Sail.revenue_eq e q ((a.tensor r).fresh (S.near.union l) n),
      Sail.revenue_eq e q (a.fresh S.near q.1), Sail.bid,Sail.bid,h]

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
