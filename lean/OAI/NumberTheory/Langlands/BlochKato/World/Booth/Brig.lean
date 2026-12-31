module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Banner

/-!
# Putting a ferry to sea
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

variable {ι : Type} [Fintype ι] {x y : W.Pattern ι} {u v : Set Wire}

variable {Fry : TimeGroup (C.G k) → W.Beam ι}

structure Brig (i) (x y : W.Pattern ι) (u v) (Fry : Gₜ → W.Beam ι) : Prop where
  left : Banner x u
  right : Banner y v
  sep : Disjoint u v
  ferry : W.Ferry i x y (u ∪ v) Fry

namespace Brig

variable (t : Brig i x y u v Fry)
include t

omit [HaveMarker] [LMS.CompletionTheory] [BasicAPI] in
theorem top (g) : Banner (Fry g).z (u ∪ v) :=
  ⟨(t.ferry.works g).valid,t.left.near.union t.right.near,(t.ferry.works g).based⟩

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI]

theorem voyage (e : b.Exchange h) (H : b.Keel (!i)) (s : H.u ⊆ u) :
    Voyage (t.left.raise H s) (t.right.bare b i)
      (fun g => (t.top g).raise H (s.trans Set.subset_union_left)) := by
  have mn g :
      ((t.top g).raise H (s.trans Set.subset_union_left)).m.mean =
        mergeAge (t.left.raise H s).m.mean (t.right.bare b i).m.mean g := by
    erw [(t.top g).mean _ e,(t.ferry.works g).span_lift,
      t.left.mean _ e,Banner.bare,t.right.mean _ e]
  refine ⟨t.sep,fun _ => rfl,mn,?_,?_,?_,?_,?_⟩
  · intro g
    rw [Sail.aim,mn,H_mergeAge,Sail.aim,Sail.aim,t.right.bare_weight,add_zero]
    exact add_right_comm ..
  · intro g
    rw [Sail.drift,mn,V_mergeAge]
  · intro g
    erw [Banner.width,(t.ferry.works g).span_width,H_mergeAge,Banner.width,
      Banner.bare,Banner.width,Keel.blank_d,zero_add,add_assoc]
  · intro P hp
    simp_rw [Banner.sail]
    exact (t.ferry.continuous P.dawn hp).sup continuous_const
  · intro g P R Q p q r
    have k := (t.ferry.works g).cover P.dawn Q.dawn R.dawn p.1 q.1 r.1
      (by simpa [Chart.dawn] using lt_of_le_of_lt (t.left.threshold s) p.2)
      (by simpa [Chart.dawn] using lt_of_le_of_lt (t.right.threshold _) q.2)
    erw [Banner.sail,Banner.sail,Banner.bare,Banner.sail,Banner.sail]
    intro D x h
    rcases sup_le_iff.mp x with ⟨xa,xb⟩
    refine sup_le (k D xa ?_) xb
    intro _ a b _ _ l m r t
    exact h _ a b _ _ l m (le_sup_of_le_left r) (le_sup_of_le_left t)

theorem sealedProfit (c : b.Convoy h) {L R : Cash}
    (a : L.Based u) (d : R.Based v) :
    Seal T.score (x.span i x.lift) (y.span i y.lift)
      (t.left.profit b i L) (t.right.profit b i R)
      (fun g => (t.top g).profit b i (L.tensor R)) := by
  have k := c.sealedAt (t.voyage c.toExchange (Keel.blank ..) (Set.empty_subset _)) a d
  erw [t.left.mean _ c.toExchange,Banner.bare,t.right.mean _ c.toExchange] at k
  exact k

end Brig

omit [HaveMarker] [LMS.CompletionTheory] [BasicAPI] in
theorem Banner.brig [SalvageAPI] (i) (a : Banner x u) (b : Banner y v)
    (s : Disjoint u v) (e : x.age = y.age)
    (f : ∀ j, (Set.range (x.age j).sig).Finite) :
    ∃ Fry, Brig i x y u v Fry := by
  obtain ⟨_,l⟩ := SalvageAPI.salvage i a.near b.near s a.valid b.valid a.based b.based e f
  exact ⟨_,a,b,s,l⟩

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
