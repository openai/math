module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Payout
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.WaterEmbed
public import OAI.NumberTheory.Langlands.BlochKato.Tank
public import OAI.NumberTheory.Langlands.BlochKato.World.Fires
public import OAI.NumberTheory.Langlands.BlochKato.StabilizeAPI

/-!
# Arithmetic tank at the stage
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

structure Reservoir (b : W.Booth T) (h : Heat W.Ext) (i : Bool) where
  orchard : b.Orchard h
  fleet : W.Fleet h
  ok (p : T.Bad) : W.AtmosphereOK h p.val
  wet (p) : b.WaterEmbed i p (b.grove i p) h
  e (p) : ((b.kit h).remote.H i p).Embed (W.outer h p.val)
  anchor (p A t) : e p (anchor _ A t) = anchor _ A t
  inlay (p) {A : Lab finiteKit} (a : Mark.Place A) (x) :
    b.grove i p ((b.kit h).far i p a x) ((W.atmosphere h p.val).eval a (e p x)).ref
  proj (p) {A : Lab finiteKit} (a : Mark.Place A) (x) :
    (W.atmosphere h p.val).eval a (e p ((e p).project x)) =
      geoProj (b.water i p (b.grove i p)) ((W.atmosphere h p.val).eval a x)

namespace Reservoir

theorem make [WaterAPI] [E.Valid] (o : b.Orchard h) (i)
    (ok : ∀ p, W.AtmosphereOK h p)
    (F : W.Fleet h) :
    ∃ V : b.Reservoir h i, V.fleet = F := by
  have t (p) := WaterAPI.works o.lit o.kit (o.pasture i p) (ok _)
  choose e anc place proj using fun p => (t p).embed
  exact ⟨⟨o,F,fun p => ok _,t,e,anc,place,proj⟩, rfl⟩

variable (V : b.Reservoir h i)

def tank : (Small).Tank i where
  big p := Big p
  inlay p _ x := V.e p x
  project p := (V.e p).project
  fuel p := V.fleet p.val

/-- Uses the big geometry directly. -/
abbrev Crew (_V : b.Reservoir h i) (A : Lab finiteKit) :=
  ∀ p : T.Bad, State (Big p) A

def board (z : (Small).Refs A) : V.Crew A := fun p => V.e p (z i p)

def land (Z : V.Crew A) : (Small).Refs A :=
  (Small).fillSide i fun p => (V.e p).project (Z p)

def cash (a : Mark.Place A) (Z : V.Crew A) : Cash :=
  fun p => ((Sky p).eval a (Z p)).ref

def pair (Z : V.Crew A) (Y' : V.Crew Y) : V.Crew (A.prod Y) :=
  fun p => Z p ⊗ₑ Y' p

theorem land_side (Z : V.Crew A) : (Small).OneSide i (V.land Z) := by
  intro p
  rw [land,Remote.fillSide_off]
  rfl

theorem land_at (Z : V.Crew A) (p) :
    V.land Z i p = (V.e p).project (Z p) := by
  rw [land,Remote.fillSide_own]

theorem board_land_eval (Z : V.Crew A) (a : Mark.Place A) (p) :
    (Sky p).eval a (V.board (V.land Z) p) =
      geoProj (b.water i p (b.grove i p)) ((Sky p).eval a (Z p)) := by
  rw [board, V.land_at,V.proj]

theorem board_zero : V.board (A:=A) 0 = 0 := by
  funext p
  exact (V.e p).map_zero ..

theorem paid [Kit.SiteAPI] (a : Mark.Place A) z :
    b.Paired i (b.chestPay h i a z) (V.cash a (V.board z)) where
  zero p := (V.orchard.kit.far i p).rank a _
  grove p := V.inlay p a _

attribute [local instance] World.good

variable [StabilizeAPI]

include V
theorem spec (p) : (W.atmosphere h (p : T.Bad).val).StabSpec :=
  (V.ok p).law.stabSpec

theorem swap (p : T.Bad) : Swap (Big p) :=
  (V.ok p).law.swap

variable (a : Mark.Place A) (q : Mark.Place Y) (d : Disjoint a.wires q.wires)

theorem cash_based (Z : V.Crew A) : (V.cash a Z).Based a.wires :=
  fun p => (MarkerBridge.Yard.holds_iff (.of_finite a.finite)).mp ((V.spec p).on a _).2

theorem cash_zero : V.cash a 0 = 0 := by
  funext p
  change ((Sky p).eval a 0).ref = 0
  rw [(V.spec p).zero]
  rfl

theorem cash_pair (Z : V.Crew A) (Y' : V.Crew Y) :
    V.cash (a.prod q d) (V.pair Z Y') = (V.cash a Z).tensor (V.cash q Y') := by
  funext p
  rw [cash,pair,(V.spec p).tens]
  exact MarkerBridge.Yard.ref_tensor ..

end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
