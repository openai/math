module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ReservoirFly
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ConvoyTandem
public import OAI.NumberTheory.Langlands.BlochKato.Kit.LeastAPI
public import OAI.NumberTheory.Langlands.BlochKato.Kit.EraseAPI

/-!
# Tank budget to permit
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

namespace Convoy

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI] [Kit.SiteAPI]
  [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
variable [Cart.WindowAPI] [SweepAPI] [Scope.SunAPI] [PaintAPI] [SalvageAPI]
variable [StabilizeAPI] [E.Valid] [ClusterAPI] [LMS.JTheory.{0}]
variable [WaterAPI] [SparkAPI] [Fam.UnfoldAPI] [Scope.ActionAPI]
  [Kit.EraseAPI]
variable (c : b.Convoy h)
include c
variable {ℓ : Nat.Primes} {D : ℕ → C.Encoder ℓ} {ρ : ℕ → ℝ}

theorem tanks (f : W.Fires h D ρ) : (Δ).engine.Tanks D ρ := by
  have v := c.orchard.kit
  have eq : airFactor C = 1 + ∑ᶠ p : T.Bad, logPrime p.val := by
    rw [airFactor,c.orchard.lit.wind_factor, finsum_eq_sum_of_fintype]
  have pos : 0 < airFactor C := by
    rw [eq,finsum_eq_sum_of_fintype]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => (logPrime_pos _).le)
  intro hk L hL i
  obtain ⟨F,u⟩ := f.fires hk L hL
  obtain ⟨V,rfl⟩ := Reservoir.make c.orchard i f.ok F
  exact ⟨_,div_pos hL pos,by rw [← eq,div_mul_cancel₀ _ pos.ne'],V.tank,⟨fun _ => u.family _⟩,
    (Kit.EraseAPI.result v c.tandem).2 (Reservoir.flywheel c u), V.embedded⟩

theorem permit [Kit.LeastAPI] (f : W.Fires h D ρ) (d : PosReal) :
    ((Δ).engine.repl d).Permit D ρ ∧ ((Δ).engine.repl d).AxisFresh :=
  Kit.LeastAPI.permit c.orchard.kit
    (Kit.EraseAPI.result c.orchard.kit c.tandem).1 f.radii_pos (c.tanks f) _

end Convoy
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
