module

public import OAI.NumberTheory.Langlands.BlochKato.World.Premium
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Wedge

/-!
# A family merging two sails

Abstracting the geometry of cloth mergers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Analysis.Langlands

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

local notation "q" => Age.u

structure Voyage (x y : b.Sail i) (z : Gₜ → b.Sail i) : Prop where
  disjoint : Disjoint x.u y.u
  based (g) : (z g).u = x.u ∪ y.u
  mean (g) : (z g).m.mean = mergeAge x.m.mean y.m.mean g
  aim (g) : (z g).aim = x.aim + q g * y.aim
  drift (g) : (z g).drift = x.drift + y.drift
  d (g) : (z g).d = x.d + q g * y.d
  continuous (P : J) (hp : P.wire ∉ x.u ∪ y.u) :
    Continuous (fun g => (z g).sail P)
  cover (g) {P R Q : J} :
    Sky (x.u ∪ y.u) x.d P → Sky (x.u ∪ y.u) y.d Q → (z g).Ok R →
      Covered (A) (x.u ∪ y.u) g P.dawn Q.dawn R.dawn
        (x.sail P) (y.sail Q) (x.sail R) ((z g).sail R)

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
