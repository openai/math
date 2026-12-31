module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SealedBills
public import OAI.NumberTheory.Langlands.BlochKato.World.BeamPrice

/-!
# Localize a sealed comparison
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

variable {Fry : TimeGroup (C.G k) → W.Beam ι}

namespace Brig

variable (t : Brig i x y u v Fry)
include t

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI]
  [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  (c : b.Convoy h)
include c

variable [Kit.SiteAPI]

theorem strike
    {p : Mark.Place A} {q : Mark.Place Y} {d : Disjoint p.wires q.wires}
    {z w} (s : (Δ).remote.OneSide i w)
    (f : b.Wharf h i u (b.chestPay h (!i) p z))
    (l : p.wires ⊆ u) (r : q.wires ⊆ v)
    (a : (Δ).Paved p x.temp) (e : x.age = y.age)
    {m V} (k : (Δ).Ceiling p q d y.temp m V z w) :
    (Δ).reckoning p x.age x.temp z + (Δ).reckoning q y.age y.temp w ≤
      (Δ).reckoning (p.prod q d) x.age (x.temp + y.temp) ((Δ).remote.tens z w) := by
  have o := c.orchard
  let Z (g) := (Δ).reckoning (p.prod q d) (Fry g).z.age (Fry g).z.temp ((Δ).remote.tens z w)
  have sealed_ : Seal T.score (x.span i x.lift) (y.span i y.lift)
      ((Δ).reckoning p x.age x.temp z) ((Δ).reckoning q y.age y.temp w) Z := by
    unfold Z
    rw [reckoning_post i _ x,reckoning_post i _ y,o.chestPay_null _ q w (funext s)]
    simp_rw [reckoning_post (A:=A.prod Y) i (p.prod q d),o.chestPay_pass _ p z q w d (funext s)]
    refine t.sealedBills c ((o.based i p z).mono l) ((o.based i q w).mono r)
      (o.paired ..) (o.paired ..) ?_ f
    rw [← o.guests_tensor i p z q w d]
    exact o.paired ..
  rw [← (t.ferry.works 1).at_one o.kit t.left.valid e rfl]
  exact sealed_.strike o.lit.score _ (fun g =>
    (t.ferry.works g).upper o.kit t.left.valid a k)

end Brig
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
