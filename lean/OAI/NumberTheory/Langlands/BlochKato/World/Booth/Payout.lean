module

public import OAI.NumberTheory.Langlands.BlochKato.World.Basket
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Tandem

/-!
# Reading placement as money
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

variable (b h) in
def chestPay (i : Bool) (p : Mark.Place A) (z : (Δ).remote.Refs A) :
    Shelf b.F i :=
  fun j => (Δ).far i j p (z i j)

def guest (b : W.Booth T) (h : Heat W.Ext)
    (i : Bool) (p : Mark.Place A) (z : (b.kit h).remote.Refs A)
    (j : T.Bad) : W.Air j.val :=
  Classical.epsilon fun a => b.grove i j (b.chestPay h i p z j) a.ref

variable (b h) in
def guests (i : Bool) (p : Mark.Place A) (z : (Δ).remote.Refs A) : Cash :=
  fun j => (b.guest h i p z j).ref

omit [LMS.CompletionTheory] in
theorem reckoning_post [Fintype T.Bad] (i) (p : Mark.Place A)
    {ι : Type} [Fintype ι] (x : Cloth G W.Ext ι) (z) :
    (Δ).reckoning p x.age x.temp z =
      x.bill (b.cart h) (post (b.chestPay h i p z) (b.chestPay h (!i) p z)) := by
  have k : post (b.chestPay h i p z) (b.chestPay h (!i) p z) = (Δ).float p z := by
    funext ⟨j,w⟩
    rcases show j = i ∨ j = (!i) by cases i <;> cases j <;> decide with rfl|rfl
    · rw [post_self]; rfl
    · rw [post_other]; rfl
  rw [k]
  rfl

namespace Orchard

variable [Kit.SiteAPI] (o : b.Orchard h) (i) (p : Mark.Place A)
  (z : (b.kit h).remote.Refs A)
include o

theorem paired :
    b.Paired i (b.chestPay h i p z) (b.guests h i p z) where
  zero j := (o.kit.far i j).rank p _
  grove j := Classical.epsilon_spec ((o.spring i j).paired ((o.kit.far i j).mem p _))

theorem based : (b.guests h i p z).Based p.wires := by
  intro j g e
  have s := (o.paired i p z).grove j
  have a := (o.spring i j).symm ((o.kit.far i j).mem p _) (z:=b.guest h i p z j) s g
  exact ((o.pasture i j).eq_iff a s).mpr ((o.kit.far i j).on p _ |>.2.1 g e)

variable (q : Mark.Place Y) (w : (b.kit h).remote.Refs Y) (d : Disjoint p.wires q.wires)

theorem guests_tensor :
    b.guests h i (p.prod q d) ((Δ).remote.tens z w) =
      (b.guests h i p z).tensor (b.guests h i q w) := by
  funext j
  have s := o.kit.far i j
  have t := (o.spring i j).tensor (s.mem p _) (s.mem q _)
    (z:=b.guest h i p z j) (w:=b.guest h i q w j)
    ((o.paired i p z).grove j) ((o.paired i q w).grove j)
    ⟨_,_,.of_finite p.finite,.of_finite q.finite,(s.on p _).2.1,(s.on q _).2.1,d⟩
  exact ((o.pasture i j).eq_iff ((o.paired (A:=A.prod Y) i (p.prod q d) ((Δ).remote.tens z w)).grove j)
    t).mpr (s.tens p q d (z i j) (w i j))

theorem chestPay_null (n : z i = 0) : b.chestPay h i p z = 0 := by
  funext j
  rw [chestPay,n]
  exact (o.kit.far i j).zero p

theorem guests_null (n : z i = 0) : b.guests h i p z = 0 := by
  funext j
  exact ((o.pasture i j).eq_iff ((o.paired i p z).grove j) (o.spring i j).zero).mpr
    (congrFun (o.chestPay_null i p z n) j)

theorem chestPay_pass (n : w i = 0) :
    b.chestPay h i (p.prod q d) ((Δ).remote.tens z w) = b.chestPay h i p z := by
  funext j
  apply ((o.pasture i j).eq_iff
    ((o.paired (A:=A.prod Y) i (p.prod q d) ((Δ).remote.tens z w)).grove j)
    ((o.paired i p z).grove j)).mp
  rw [o.guests_tensor,o.guests_null _ _ _ n]
  exact Mega.Ref.tensor_zero _

end Orchard
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
