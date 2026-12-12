module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.LowerFlag
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Generation

/-!
# A center program

What will suffice per good scale: a broadcast with readings at chosen
picks for all center realizations. Relative arithmetic paths
are measured from a shared pick.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport

variable [Tangent.Current]
variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

structure Broadcast (S : Scale) (v : ℕ) (N : ℕ → ℕ) where
  good : S.Good
  U : SynchronizedLattices.{1} (sLog S.k) S.Packet
  refpt : S.Pick
  picks (s : U.Spot) : S.PacketPick s.2
  β : U.Desk → ★ℝ
  window (d) : β d ∈ Set.Icc S.b₀ S.b₁
  meter (s : U.Spot) : Measure S.k (β s.1) v N (U.board s)

def scene {S : Scale} (X : ComparisonFamily S.diagram i) (F : ModuleFlag S.K i)
    (D : S.Pick → GL i (★ℝ)) (p : S.Pick) : Case i :=
  ⟨push (X.P p).val (F.vecScale (S.twist p)), quiescent (X.H p), D p⟩

namespace Broadcast

variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} (b : Broadcast S v N)

abbrev visit (s : b.U.Spot) : S.Pick := ⟨s.2,b.picks s⟩

abbrev station : MeasurementSystem S.k v N b.U.Spot where
  huge := b.good.k
  b := b.U.board
  β s := b.β s.1
  d := b.meter
  traffic := b.U.traffic

abbrev travel (X : ComparisonFamily S.diagram i) (s : b.U.Spot) :=
  X.across (b.visit s) (0 : ★ℤ) b.refpt (0 : ★ℤ)

structure Read (X : ComparisonFamily S.diagram i) (F : ModuleFlag S.K i)
    (D : S.Pick → GL i (★ℝ)) : Prop extends S.Solid X D where
  good : F.Good
  audible : b.station.Audible (fun s => scene X F D (b.visit s)) (b.travel X)

def Whole : Prop :=
  ∀ {i : Type} [Fintype i] [DecidableEq i] {X : ComparisonFamily S.diagram i} {F D},
    (mill S).CReal X F D → b.Read X F D

end Broadcast

def CentersDefined (v : ℕ) (N : ℕ → ℕ) (c : ★ℝ) : Prop :=
  ∀ (S : Scale), S.Good → c ≤ S.C → ∃ b : Broadcast S v N, b.Whole

end OAI.AlgebraicGeometry.ZilberPink.Availability
