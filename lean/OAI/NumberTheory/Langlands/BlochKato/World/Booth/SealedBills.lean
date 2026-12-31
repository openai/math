module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Brig
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Wharf
import OAI.NumberTheory.Langlands.BlochKato.Descent.Cloth.ClothQuake

/-!
# Sealing Euler bills with a horizontal catalyst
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

open Analysis.Langlands

variable (t : Brig i x y u v Fry)
include t

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI]
  [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  (c : b.Convoy h)
include c

variable {L R : W.Basket T} {l r' z : Shelf b.F i}
    (a : L.Based u) (d : R.Based v)
    (p : b.Paired i l L) (q : b.Paired i r' R)
    (s : b.Paired i z (L.tensor R))

omit [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] in
include a d p q s in
private theorem of_tender {H : b.Keel (!i)} (sub : H.u ⊆ u)
    {m} (w : b.Tender h i H m) :
    Seal T.score (x.span i x.lift) (y.span i y.lift)
      (x.bill (b.cart h) (post l m)) (y.bill (b.cart h) (post r' 0))
      (fun g => (Fry g).z.bill (b.cart h) (post z m)) := by
  have g := c.sealedAt (t.voyage c.toExchange H sub) a d
  erw [t.left.mean _ c.toExchange,Banner.bare,t.right.mean _ c.toExchange,
    t.left.redeem _ c.toExchange w p, t.right.redeem _ c.toExchange (c.zero i) q] at g
  simp_rw [Banner.redeem _ _ c.toExchange w s] at g
  exact g

include a d p q s in
theorem sealedBills {m} (w : b.Wharf h i u m) :
    Seal T.score (x.span i x.lift) (y.span i y.lift)
      (x.bill (b.cart h) (post l m)) (y.bill (b.cart h) (post r' 0))
      (fun g => (Fry g).z.bill (b.cart h) (post z m)) := by
  obtain ⟨H,M,e,g⟩ := w.path
  have s₀ (n) := t.of_tender c a d p q s (g n).1 (g n).2
  have tend := Cloth.tendsto_bill c.meter t.left.backed tendsto_const_nhds e
    (Eventually.of_forall fun _ => c.full p) (Eventually.of_forall fun n => (g n).2.full)
  have zero : Tendsto (fun n => gapSum (M n) m) atTop (𝓝 0) := by
    simpa [gapSum] using tendsto_finsetSum Finset.univ (fun j _ =>
      ((tendsto_pi_nhds.mp e j).dist (tendsto_const_nhds (x:=m j))).const_mul (logPrime j.val))
  have ε := zero.mul_const (Age.V (x.span i x.width) + Age.V (y.span i y.width) + gapSum z 0)
  rw [zero_mul] at ε
  refine Seal.lock tend ε s₀ ?_
  intro n k
  have h := Cloth.bill_dist c.meter (t.top k).valid (t.top k).backed
    (c.full s) (g n).2.full w.full
  rwa [(t.ferry.works k).span_width,V_mergeAge] at h

end Brig
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
