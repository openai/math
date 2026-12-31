module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Seal
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Voyage
public import OAI.NumberTheory.Langlands.BlochKato.World.Basket

/-!
# API for D8 raw packet price comparison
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
variable [Fintype T.Bad] {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T

open Convolution

structure Convoy (b : W.Booth T) [b.F.Sound] [AxisAPI] (h : Heat W.Ext) : Prop
    extends b.Exchange h where
  sealedAt {i : Bool} {x y : b.Sail i} {z} (s : Voyage x y z) {L R : Cash} :
    L.Based x.u → R.Based y.u →
      Seal T.score x.m.mean y.m.mean (x.revenue L) (y.revenue R)
        (fun g => (z g).revenue (L.tensor R))
  passive {i : Bool} (S : b.Sail i) {u} (l : Local u) (d : Disjoint S.u u)
      {L R : Cash} (a : L.Based S.u) (b : R.Based u) :
    S.revenue (L.tensor R) = S.revenue L

variable [b.F.Sound] [AxisAPI] {h : Heat W.Ext}

theorem Exchange.full (e : b.Exchange h) {x z} (p : b.Paired i x z) : Full x := by
  obtain ⟨j,rfl⟩ : ∃ j, i = (!j) := ⟨_,(Bool.not_not i).symm⟩
  obtain ⟨_,_,t,h⟩ := e.liquid p
  exact full_limit t (Eventually.of_forall fun n => (h n).full)

theorem Exchange.revenue (e : b.Exchange h) {S : b.Sail i} {y}
    (t : b.Tender h i S.H y)
    {ι : Type} [Fintype ι] {x} (a : Cloth.Backed (ι:=ι) T x) (r : S.l = x.stitches)
    {w z} (p : b.Paired i w z) :
    S.revenue z = x.bill (b.cart h) (post w y) := by
  obtain ⟨_,q,_,d,_⟩ := S.round z z
  exact (S.revenue_eq e q d).trans (t.redeem S a r rfl p q d)

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
