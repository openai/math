module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SparkPay
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.EscrowPair
public import OAI.NumberTheory.Langlands.BlochKato.Kit.ReckoningFlow
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Sparks to receipts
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

structure Burst (p : Pulse G (C.A k) Y Z) (d : Kit.Dais Y Z) where
  ε : ℕ → ℝ
  zero : Tendsto ε atTop (𝓝 0)
  q : ℕ → Dial W.Ext
  x : ℕ → W.Pattern (C.A k)
  y : ℕ → W.Pattern (C.A k)
  spark (n) : b.Spark h V.fleet i p d (q n) (x n) (y n) (ε n)
  steps : (Set.range p.age.sig).Finite

namespace Burst

open Analysis.Langlands Langlands

variable {V} (t : V.Burst p d)

include t
theorem pitch : Pitched T (Kit.groove p) := by
  rw [← (t.spark 0).age_y]
  exact (t.spark 0).valid_y.pitched

theorem fin (n j) : (Set.range ((t.y n).age j).sig).Finite := by
  rw [(t.spark n).age_y, Kit.groove, Age.sig_mask]
  refine (t.steps.insert 0).subset ?_
  rintro _ ⟨z,rfl⟩
  unfold Set.indicator
  split
  · exact Or.inr ⟨z,rfl⟩
  · exact Or.inl rfl

theorem hum : Tendsto (fun n => (Δ).dubbed (t.q n)) atTop (𝓝 ((Δ).hum d 1)) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (t.spark n).near) t.zero)

theorem mask_limit : Tendsto (fun n => (t.y n).temp) atTop (𝓝 ((Δ).carry p d)) := by
  refine tendsto_pi_nhds.mpr (fun j => ?_)
  simp_rw [fun n => (t.spark n).temp_y]
  exact ((Isometry.of_dist_eq (Score2.dist_smul _)).continuous.tendsto _).comp t.hum

variable [Fintype T.Bad] [b.F.Sound] [AxisAPI] [Kit.SiteAPI]
  [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]

theorem low_limit :
    Tendsto (fun n => low b h p d (t.q n) (t.ε n)) atTop (𝓝 ((Δ).ringout p d)) := by
  unfold low Kit.ringout
  rw [← sub_zero ((Δ).reckoning ..)]
  exact (Kit.flow V.orchard.kit d.place t.pitch
    (tendsto_pi_nhds.mpr fun _ => t.hum) tendsto_const_nhds).sub t.zero

variable [StabilizeAPI] [E.Valid] [ClusterAPI] [LMS.JTheory.{0}] (c : b.Convoy h)
include c

theorem single :
    (Δ).ringout p d ≤ (Δ).reckoning d.place (Kit.groove p) ((Δ).carry p d)
      (V.land (V.drive Y Z)) := by
  refine le_of_tendsto_of_tendsto' t.low_limit
    (Kit.flow V.orchard.kit d.place t.pitch t.mask_limit tendsto_const_nhds) (fun n => ?_)
  rw [← (t.spark n).age_y]
  exact (pay (t.spark n) c.toExchange).trans
    ((V.escrow (mask (t.spark n)) d.place c.toExchange).project _)

theorem double [SalvageAPI]
    {a : Mark.Place A} {s : Disjoint a.wires d.place.wires}
    {z} (hz : (Small).OneSide i z)
    (u : (Δ).Muffled p d a s i z)
    {m} (hm : m ∈ closure {x | (Δ).Paved a x}) :
    V.Receipt (V.pair (V.board z) (V.drive Y Z))
      ((Δ).reckoning (a.prod d.place s) (Kit.groove p) (m+(Δ).carry p d))
      ((Δ).reckoning a (Kit.groove p) m z + (Δ).ringout p d) := by
  obtain ⟨w,g,hw⟩ := mem_closure_iff_seq_limit.mp hm
  have ht : Tendsto (fun n => w n+(t.y n).temp) atTop (𝓝 (m+(Δ).carry p d)) :=
    tendsto_pi_nhds.mpr (fun j => by
      simpa [Score2.coneAdd_eq] using
        (tendsto_pi_nhds.mp hw j).coneAdd (tendsto_pi_nhds.mp t.mask_limit j))
  refine Receipt.limit (fun n => (Δ).reckoning (a.prod d.place s) (Kit.groove p)
    (w n+(t.y n).temp)) _ (fun n => ?_) (fun _ =>
      Kit.flow V.orchard.kit _ t.pitch ht tendsto_const_nhds)
      ((Kit.flow V.orchard.kit _ t.pitch hw tendsto_const_nhds).add t.low_limit)
  have k := @u _ (t.spark n).trims _ (V.land_side (V.fuel Y))
  rw [← V.land_drive d,← funext (t.spark n).temp_y] at k
  rw [← (t.spark n).age_y]
  exact V.insert c hz (g n) (mask (t.spark n)) (t.fin n) _ k (pay (t.spark n) c.toExchange)

end Burst
end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
