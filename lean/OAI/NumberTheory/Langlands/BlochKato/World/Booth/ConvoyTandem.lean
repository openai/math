module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.BrigStrike
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.QuietBill
public import OAI.NumberTheory.Langlands.BlochKato.Kit.TenderTest
import OAI.NumberTheory.Langlands.BlochKato.Kit.Lay

/-!
# Two-price comparison with horizontal remote present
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
  {stk : Stock E.R} {W : World C k B E r stk} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [BasicAPI]
variable {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T

open Convolution

open Lab EN
variable {h : Heat W.Ext} {A Y : Lab finiteKit}

local notation "Δ" => b.kit h

namespace Convoy

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI]
  [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  (c : b.Convoy h)
include c

variable [Kit.SiteAPI] [SalvageAPI]

theorem test (i) (p : Mark.Place A) (z : (Δ).remote.Refs A) :
    ∃ u, Local u ∧ (Δ).TenderTest p z i u := by
  obtain ⟨u,n,f⟩ := c.toExchange.wharf i p z
  refine ⟨u,n,?_,?_⟩
  · intro _ _ _ q d away _ t _ hx w s
    obtain ⟨v,l,g,r,x,vx,bx,rfl,rfl⟩ := Kit.lay c.orchard.kit t hx _
      (Local.of_finite q.finite) d
    have a : Banner x v := ⟨vx,l,bx⟩
    exact (a.mono (n.union l) Set.subset_union_right).passive c q d
      (g.trans Set.subset_union_right) (away.union_left r) s (f.mono Set.subset_union_left)
  · intro _ _ _ q d away _ t stairs _ _ hx hy w s _ _ _ k
    obtain ⟨v,l,g,r,x,vx,bx,rfl,rfl⟩ := Kit.lay c.orchard.kit t hx _
      (Local.of_finite q.finite) d
    obtain ⟨v',l',g',r',y,vy,by',e,rfl⟩ := Kit.lay c.orchard.kit t hy _
      (n.union l) (away.union_left r).symm
    have a : Banner x v := ⟨vx,l,bx⟩
    obtain ⟨_,b⟩ := (a.mono (n.union l) Set.subset_union_right).brig i
      (show Banner y v' from ⟨vy,l',by'⟩) r'.symm e.symm stairs
    have a := b.strike c s (f.mono Set.subset_union_left)
      (g.trans Set.subset_union_right) g' hx e.symm k
    rwa [e] at a

theorem tandem [Fam.SweepAPI] [Cart.WindowAPI] [Fam.UnfoldAPI] [Scope.ActionAPI] :
    (Δ).Tandem :=
  Kit.tested_tandem c.orchard.kit (fun p z i => c.test i p z)

end Convoy
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
