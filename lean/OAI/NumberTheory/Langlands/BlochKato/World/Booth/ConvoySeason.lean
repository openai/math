module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ConvoyBuild
import OAI.NumberTheory.Langlands.BlochKato.StageValueAPI
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.OrchardBuild
public import OAI.NumberTheory.Langlands.BlochKato.World.Scalar
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ExchangeBuild

/-!
# Gathering upstream ingredients for the convoy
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

variable [E.Valid] [b.F.Sound]
  [AxisAPI] [OrdinaryAPI] [RRAPI] [Scope.RoomAPI]
  [BT.AptAPI.{0}] [Scope.SunAPI] [DivisorTheory] [TransverseAPI] [PastureAPI]
  [LMS.JTheory.{0}] [Mega.HaveCross] [Stabilization] [Motif.Pricing] [Convolution.Theory]

theorem Lit.has_convoy {h : Heat W.Ext} (l : b.Lit h) : b.Convoy h := by
  have o := l.orchard
  have := b.payload.toScene.divisorAlgebra
  have := b.stagePayload.toScene.divisorAlgebra
  exact convoy (make_exchange o.kit.meter (W.motifLaw b.stagePayload.tallies 0) o)

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
