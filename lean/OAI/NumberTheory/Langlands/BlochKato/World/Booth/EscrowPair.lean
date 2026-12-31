module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.EscrowBanner
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Brig
public import OAI.NumberTheory.Langlands.BlochKato.World.BeamPrice
public import OAI.NumberTheory.Langlands.BlochKato.ReservoirSplit
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Lay

/-!
# Receipt for a mixed insertion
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


open Lab EN
variable {h : Heat W.Ext} {A Y : Lab finiteKit}

local notation "Δ" => b.kit h

local notation "Small" => Kit.remote Δ
local notation "Big" j:arg => W.outer h (Subtype.val j)
local notation "Sky" j:arg => W.atmosphere h (Subtype.val j)

namespace Reservoir

variable (V : b.Reservoir h i)

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI] [Kit.SiteAPI] [StabilizeAPI] [E.Valid] [ClusterAPI]
variable [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [SalvageAPI]
variable (c : b.Convoy h)
include c

variable {ι : Type} [Fintype ι] {y : W.Pattern ι}

theorem insert
    {p : Mark.Place A} {q : Mark.Place Y} {d : Disjoint p.wires q.wires}
    {z} (s : (Small).OneSide i z)
    {x} (a : (Δ).Paved p x) (t : Banner y q.wires)
    (fin : ∀ j, (Set.range (y.age j).sig).Finite)
    (Z : V.Crew Y) {m w}
    (k : (Δ).Ceiling p q d y.temp m w z (V.land Z))
    {cost} (pay : cost ≤ V.take t q Z) :
    V.Receipt (V.pair (V.board z) Z)
      ((Δ).reckoning (A:=A.prod Y) (p.prod q d) y.age (x+y.temp))
      ((Δ).reckoning p y.age x z + cost) := by
  obtain ⟨u,l,sub,both,x,vx,bx,e,rfl⟩ := Kit.lay V.orchard.kit
    t.valid.pitched a q.wires t.near d
  have left : Banner x u := ⟨vx,l,bx⟩
  obtain ⟨F,r⟩ := left.brig i t both e (by rw [e]; exact fin)
  let out := V.pair (V.board z) Z
  have sl : Seal T.score (Cloth.span x i x.lift) (y.span i y.lift)
      ((Δ).reckoning p x.age x.temp z) (V.take t q Z)
      (fun g => V.take (r.top g) (p.prod q d) out) := by
    rw [← V.take_board left _ c.toExchange s]
    simp_rw [take,out,V.cash_pair]
    exact r.sealedProfit c ((V.cash_based p _).mono sub) (V.cash_based q Z)
  have val := V.orchard.kit
  have es g := V.escrow (A:=A.prod Y) (r.top g) (p.prod q d) c.toExchange
  rw [← e,← show _ = (Δ).reckoning (A:=A.prod Y) (p.prod q d) x.age (x.temp+y.temp)
    from funext ((r.ferry.works 1).at_one (A:=A.prod Y) val vx e rfl (p.prod q d))]
  refine (es 1).receipt ((add_le_add le_rfl pay).trans (sl.strike V.orchard.lit.score
    (T.form (T.rel (∑ j, m j • y.age j)) * w) (fun g => ?_)))
  refine ((es g).project out).trans ?_
  dsimp only [out]
  rw [V.land_pair d s]
  exact (r.ferry.works g).upper val vx a k

end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
