module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SlimProfit
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Receipt

/-!
# Escrowed profits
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

namespace Reservoir

open Langlands

variable (V : b.Reservoir h i)

variable {ι : Type} [Fintype ι] {x : W.Pattern ι} {u : Set Wire}
variable [Fintype T.Bad] [b.F.Sound] [AxisAPI]
variable (s : Banner x u) (a : Mark.Place A)

def take (s : Banner x u) (a : Mark.Place A) (Z : V.Crew A) :=
  s.profit b i (V.cash a Z)

variable [Kit.SiteAPI] (e : b.Exchange h)
include e

theorem take_board {z} (hz : (Small).OneSide i z) :
    V.take s a (V.board z) = (Δ).reckoning a x.age x.temp z := by
  rw [reckoning_post i, V.orchard.chestPay_null _ a z (funext hz)]
  exact s.profit_eq e (V.paid ..)

attribute [local instance] World.good
variable [StabilizeAPI] [E.Valid] [ClusterAPI]
theorem escrow : V.Escrow ((Δ).reckoning a x.age x.temp) (V.take s a) := by
  have l : Local a.wires := .of_finite a.finite
  obtain ⟨P,n,hp,_⟩ := pack_round (s.near.union l) (s.bare b i).nonneg
  have p : (s.bare b i).Ok P.chart := ⟨fun h => n (.inl h),by simpa using hp⟩
  let r (j : T.Bad) (y : W.Air j.val) := W.tip j.val y.ref (seed x i P)
  let m := x.span i x.lift
  let d := T.score.Q m + (P.size - m.H) * m.V -
    P.size * (W.stage.gauge 0 (slim x i P)).toReal
  let g (j : T.Bad) (z : State (Big j) A) := P.size * r j ((Sky j).eval a z)
  have f (Z) : V.take s a Z = d + ∑ j, g j (Z j) := by
    rw [take,s.slimProfit e p _ ((V.cash_based a Z).fresh l fun h => n (.inr h))]
    dsimp only [poise,g,r,cash,d,m]
    rw [← Finset.mul_sum]; ring
  refine ⟨⟨d,g,fun j => ⟨geoConvex_univ,?_⟩, f⟩,fun _ => V.take_board _ _ e, ?_⟩
  · have c : GeoConcaveOn Set.univ (r j) := (V.wet j).concave _
    intro x _ y _ t ht ht'
    dsimp only [g]
    rw [mul_left_comm (1-t), mul_left_comm t, ← mul_add,
      (Isometry.of_dist_eq ((V.spec j).dist_eval a)).interp]
    exact mul_le_mul_of_nonneg_left (c.2 (Set.mem_univ _) (Set.mem_univ _) ht ht') P.size_pos.le
  · intro X
    rw [← V.take_board s a e (V.land_side X),f,f]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ?_ P.size_pos.le)
    rw [V.board_land_eval]
    exact (V.wet j).improves (s.slimWet e p j) _

end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
