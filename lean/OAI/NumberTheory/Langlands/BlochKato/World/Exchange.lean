module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.ShelfFull
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Orchard
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Sail
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.KeelLine
public import OAI.NumberTheory.Langlands.BlochKato.World.PoiseLaw
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Cart

/-!
# D6 output: the exchange

This API gives conversion between Euler prices and arithmetic prices for a sail,
and generation of its horizontal inputs.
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

abbrev _root_.OAI.NumberTheory.Langlands.BlochKato.World.Basket (W : World C k B E r s) (T : Surface G) :=
  ∀ p : T.Bad, W.Visit p.val

structure Paired (b : W.Booth T) (i : Bool) (x : Shelf b.F i) (z : W.Basket T) : Prop where
  zero (p) : rk (x p) = 0
  grove (p) : b.grove i p (x p) (z p)

variable {b : W.Booth T} {i : Bool} [Fintype T.Bad]

def Sail.bid (S : b.Sail i) (z : W.Basket T) (Q : J) :=
  T.score.Q S.l.mean + (Q.width - S.aim) * S.drift -
    (S.fee Q - W.poise z (S.sail Q))

structure Tender (b : W.Booth T) (h : Heat W.Ext) (i : Bool)
    (H : b.Keel (!i)) (y : Shelf b.F (!i)) : Prop where
  full : Full y
  redeem (S : b.Sail i) {ι : Type} [Fintype ι] {x : Cloth G W.Ext ι} :
    x.Backed T → S.l = x.stitches → S.H = H →
    ∀ {v z}, b.Paired i v z → ∀ {Q}, S.Ok Q → (∀ p, Apart (z p) Q.wire) →
      S.bid z Q = x.bill (b.cart h) (post v y)

structure Exchange (b : W.Booth T) [b.F.Sound] [AxisAPI] (h : Heat W.Ext) : Prop where
  orchard : b.Orchard h
  meter : (b.cart h).Meter
  motif : Motif.Law W.stage 0
  across {i : Bool} {S : b.Sail i} (z : W.Basket T) {P Q} :
    S.Ok P → S.Ok Q → (∀ j, Apart (z j) P.wire) → (∀ j, Apart (z j) Q.wire) →
    S.bid z P = S.bid z Q
  zero (i : Bool) : b.Tender h i (Keel.blank ..) 0
  liquid {i : Bool} {y z} (a : b.Paired (!i) y z) :
    ∃ (H : ℕ → _), ∃ u, Tendsto u atTop (𝓝 y) ∧ ∀ n : ℕ, b.Tender h i (H n) (u n)

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
