module

public import OAI.NumberTheory.Langlands.BlochKato.BeamShape
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Convoy
import OAI.NumberTheory.Langlands.BlochKato.Descent.Cloth.Metrics

/-!
# Raising cloth to profit banners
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

structure Banner (x : W.Pattern ι) (u : Set Wire) : Prop where
  valid : x.Valid
  near : Local u
  based : x.stitches.Based u

namespace Banner

open Analysis.Langlands

variable (a : Banner x u)
include a

omit [HaveMarker] [LMS.CompletionTheory] [BasicAPI] in
theorem backed : x.Backed T :=
  ⟨a.valid.stitches, Kit.Rotate.tray a.valid.pitched, a.valid.center⟩

omit [HaveMarker] [LMS.CompletionTheory] [BasicAPI] in
theorem mono {v} (l : Local v) (s : u ⊆ v) : Banner x v :=
  ⟨a.valid,l,a.based.mono s⟩

def raise (a : Banner x u) {i} (H : b.Keel (!i)) (j : H.u ⊆ u) : b.Sail i where
  H := H
  l := x.stitches
  u := u
  sub := j
  valid := (a.backed (T:=T)).1
  near := a.near
  based := a.based

variable [b.F.Sound] [AxisAPI]

variable (b i) in
abbrev bare (a : Banner x u) : b.Sail i :=
  a.raise (Keel.blank ..) (Set.empty_subset _)
variable {H : b.Keel (!i)} (j : H.u ⊆ u)

section
omit [LMS.CompletionTheory] [BasicAPI] [b.F.Sound] [AxisAPI]
theorem cap :
    (a.raise H j).m.cap = x.span i x.width := by
  rw [Stitches.motif_cap,x.span_width]; rfl

theorem width :
    (a.raise H j).d = H.d + Age.H (x.span i x.width) := by
  rw [Sail.d,a.cap]; rfl

theorem threshold : Age.H (x.span i x.width) ≤ (a.raise H j).d := by
  rw [a.width]; exact le_add_of_nonneg_left H.nonneg

end

theorem mean [Fintype T.Bad] (e : b.Exchange h) :
    (a.raise H j).m.mean = x.span i x.lift := by
  rw [Stitches.motif_mean,a.valid.span_lift e.meter.std.top]; rfl

omit [LMS.CompletionTheory] [BasicAPI] [b.F.Sound] [AxisAPI] in
theorem sail (P : J) :
    (a.raise H j).sail P = W.activation i x P.dawn ⊔ H.high P := rfl

omit [LMS.CompletionTheory] in
theorem bare_weight : (a.bare b i).H.weight = 0 := by
  change (Keel.blank b _).weight = _
  rw [Keel.weight, Keel.blank_model]
  simp [b.F.ax.charges_free]

variable [Fintype T.Bad]

variable (b i) in
def profit (a : Banner x u) (z : Cash) := (a.bare b i).revenue z

theorem redeem (e : b.Exchange h)
    {w} (r : b.Tender h i H w) {v z} (p : b.Paired i v z) :
    (a.raise H j).revenue z = x.bill (b.cart h) (post v w) :=
  e.revenue r a.backed rfl p

theorem profit_eq (e : b.Exchange h) {v z} (p : b.Paired i v z) :
    a.profit b i z = x.bill (b.cart h) (post v 0) :=
  a.redeem _ e (e.zero i) p

end Banner
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
