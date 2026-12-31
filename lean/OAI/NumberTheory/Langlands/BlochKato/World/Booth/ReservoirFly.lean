module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Travel
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SparkBurst
public import OAI.NumberTheory.Langlands.BlochKato.Embedded

/-!
# The flywheel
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
variable {h : Heat W.Ext} {A : Lab finiteKit} {Y Z : ALab finiteKit}

local notation "Δ" => b.kit h

local notation "Small" => Kit.remote Δ
local notation "Big" j:arg => W.outer h (Subtype.val j)
local notation "Sky" j:arg => W.atmosphere h (Subtype.val j)

namespace Reservoir

variable (V : b.Reservoir h i)
variable {p : Pulse (C.G k) (C.A k) Y Z} {d : Kit.Dais Y Z}
  {q : Dial W.Ext} {x y : W.Pattern (C.A k)} {ε : ℝ}

local notation "Pair" => ALab.lab (ALab.prod Y Z)

theorem embedded [StabilizeAPI] : V.tank.Embedded where
  swap := V.swap
  shaped p := ⟨V.e p,V.anchor p, fun _ _ => rfl, fun _ _ => rfl⟩

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI] [Kit.SiteAPI]
  [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
variable [Cart.WindowAPI] [SweepAPI] [Scope.SunAPI] [PaintAPI] [SalvageAPI]
variable [StabilizeAPI] [E.Valid] [ClusterAPI] [LMS.JTheory.{0}]
variable (c : b.Convoy h)
include c

variable {V}

theorem Burst.fly (t : V.Burst p d) : (Δ).FlyTest V.tank p d where
  projected := by
    have s := t.single c
    rw [V.land_drive d] at s
    exact s
  warmed hz upper _ hx g _ ht l :=
    (t.double c hz upper hx).travel g t.pitch l ht

theorem flywheel [SparkAPI] {ℓ : Nat.Primes}
    {D : ℕ → C.Encoder ℓ} {ρ : ℕ → ℝ} {L}
    (f : W.FiresAux h D ρ L V.fleet) :
    (Δ).Flywheel D ρ L V.tank := by
  intro Y Z hy hz N p hp fin d
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have pos n : 0 < ε n := by unfold ε; positivity
  choose q x y t using fun n =>
    SparkAPI.sparks V.orchard.lit V.orchard.kit f hy hz hp d (pos n)
  exact Burst.fly c ⟨ε,tendsto_one_div_add_atTop_nhds_zero_nat,q,x,y,t,fin⟩

end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
