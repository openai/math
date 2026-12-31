module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Banner
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Wharf

/-!
# Bill stability under a fresh remote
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

variable {ι : Type} [Fintype ι] {x y : W.Pattern ι} {u v : Set Wire}

namespace Banner

variable (t : Banner x u)
include t

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI]
  [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  (c : b.Convoy h)
include c

theorem quiet {L R : Cash} {l z : Shelf b.F i}
    (lv : Local v) (r : Disjoint u v) (a : L.Based u) (d : R.Based v)
    (p : b.Paired i l L) (s : b.Paired i z (L.tensor R))
    {m} (w : b.Wharf h i u m) :
    x.bill (b.cart h) (post z m) = x.bill (b.cart h) (post l m) := by
  obtain ⟨H,M,e,g⟩ := w.path
  have tend v (f : Full v) := Cloth.tendsto_bill c.meter t.backed tendsto_const_nhds e
    (Eventually.of_forall fun _ => f) (Eventually.of_forall fun n => (g n).2.full)
  refine tendsto_nhds_unique ((tend z (c.full s)).congr fun n => ?_) (tend l (c.full p))
  have k := c.passive (t.raise (H n) (g n).1) lv r a d
  rwa [t.redeem _ c.toExchange (g n).2 s,t.redeem _ c.toExchange (g n).2 p] at k
theorem passive [Kit.SiteAPI]
    {p : Mark.Place A} (q : Mark.Place Y)
    (d : Disjoint p.wires q.wires) (a : p.wires ⊆ u) (r : Disjoint u q.wires)
    {z w} (s : (Δ).remote.OneSide i w)
    (f : b.Wharf h i u (b.chestPay h (!i) p z)) :
    (Δ).reckoning (p.prod q d) x.age x.temp ((Δ).remote.tens z w) =
      (Δ).reckoning p x.age x.temp z := by
  have o := c.orchard
  rw [reckoning_post i _ x,reckoning_post i _ x,
    o.chestPay_pass _ p z q w d (funext s)]
  refine t.quiet c (.of_finite q.finite) r
    ((o.based i p z).mono a) (o.based i q w) (o.paired i p z) ?_ f
  rw [← o.guests_tensor i p z q w d]
  exact o.paired _ _ _

end Banner
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
