module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Banner
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ClusterAPI
import OAI.NumberTheory.Langlands.CopiesCost

/-!
# Profit formula at a packed horizontal slot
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

open Convolution

open Lab EN
variable {h : Heat W.Ext} {A Y : Lab finiteKit}

local notation "Δ" => b.kit h

variable {ι : Type} [Fintype ι] {x y : W.Pattern ι} {u v : Set Wire}

variable [b.F.Sound] [AxisAPI]


def slim (x : W.Pattern ι) (i : Bool) (P : Pack) :=
  x.stitches.slim W.fresh.emb (!i) W.stage 0 P

def seed (x : W.Pattern ι) (i : Bool) (P : Pack) : Cut W.mega.space :=
  .place (.single 0) (slim x i P)

namespace Banner
variable (a : Banner x u)

local notation "S" => a.bare b i

omit [LMS.CompletionTheory] in
theorem bare_sail {P : Pack} (p : (S).Ok P.chart) :
    (S).sail P.chart = .copies P.keys (slim x i P) := by
  have r := (S).H.size (Sail.backs p)
  rw [Chart.dawn, Chart.reindex_chart,b.stagePayload.mds.obj_chart,a.bare_weight] at r
  have e : (S).H.high P.chart = ⊥ := by
    have h := (S).H.has (Sail.backs p)
    rw [Chart.dawn,Chart.reindex_chart,b.stagePayload.mds.obj_chart] at h
    exact h.size_eq_zero.mp r
  rw [Sail.sail,e,sup_bot_eq,Chart.dawn,Chart.reindex_chart]
  exact Stitches.slot_slim ..

omit [LMS.CompletionTheory] in
theorem bare_fee {P : Pack} (p : (S).Ok P.chart) :
    (S).fee P.chart = P.size * (W.stage.gauge 0 (slim x i P)).toReal := by
  change ((W.stage.gauge 0).cut ((S).sail P.chart)).toReal = _
  rw [a.bare_sail p,(W.stage.gauge 0).cut_copies,P.card_keys]
  simp [Pack.size]
variable [Fintype T.Bad] [E.Valid] [ClusterAPI] (e : b.Exchange h)
include e

theorem slimProfit {P : Pack} (p : (S).Ok P.chart)
    (Z : Cash) (s : ∀ j, Apart (Z j) P.wire) :
    a.profit b i Z =
      let m := x.span i x.lift
      T.score.Q m + (P.size - m.H) * m.V -
        P.size * ((W.stage.gauge 0 (slim x i P)).toReal - W.poise Z (seed x i P)) := by
  have k : W.poise Z ((S).sail P.chart) = P.size * W.poise Z (seed x i P) := by
    rw [a.bare_sail p,poise,poise,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [(ClusterAPI.cluster e.orchard.lit (e.orchard.pasture i j)
      (e.orchard.spring i j)).copies,P.card_keys]
    rfl
  dsimp only
  have m : (S).m.mean = x.span i x.lift := a.mean _ e
  rw [profit,Sail.revenue,Sail.premium_eq e p s,a.bare_fee p,k,
    Sail.aim,a.bare_weight,add_zero,Sail.drift,m,show (P.chart : J).width = P.size by simp]
  ring

theorem slimWet {P : Pack} (p : (S).Ok P.chart) (j : T.Bad) :
    b.Wet i j (b.grove i j) (slim x i P) := by
  refine (ClusterAPI.cluster e.orchard.lit (e.orchard.pasture i j)
    (e.orchard.spring i j)).wet _ (S).valid _ a.near a.based _ p.1 ?_
  rw [← Stitches.motif_cap]
  have h : (S).m.cap.H ≤ (S).d := le_add_of_nonneg_left (S).H.nonneg
  exact (show (S).m.cap.H < P.size by simpa using h.trans_lt p.2)
end Banner
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
