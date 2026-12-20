module
public import OAI.NumberTheory.EllipticRank.Desk.Hit
public import OAI.NumberTheory.EllipticRank.ScaleOracle
public import OAI.NumberTheory.EllipticRank.Low.Result

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

lemma lane_bound : receipt.Mod (hlog (hcard z.M.L)) := by
  have p : (1 : ℝˢ) ≤ hcard z.M.L := by trop
  have : 0 ≤ hlog (hcard z.M.L) := by standardize with p; exact Real.log_nonneg p
  change StageSize.floorG.Mod _
  trop [z.log_volume]

lemma room : 1 ≺ₐ[receipt.v] (z.pairing .mid).cold.A := by
  rw [show (z.pairing .mid).cold.A = logHorizonCore from (z.fuel .mid).budget]
  change _ ≺ₐ[StageSize.floorG.v] _
  trop [Slack_horizon_gap (by decide : 0 < 600000000)]

lemma discount : z.M.rate.val ≺ₐ[z.M.h.v] 1 := by
  change _ ≺ₐ[StageSize.H.v] _
  trop [z.ready.watered.rebate]

attribute [local implicit_reducible] Span.sheets Rolling.trial
open Low OAI.NumberTheory.RankCircuits.XTR
namespace Hit
variable {z} {p : Concert} [Rooted z.M] (d : z.Hit p)

abbrev scope : Scope d.b.sheets.toParams :=
  ⟨receipt,by change StageSize.floorG ≤ EjS 17; trop, by change StageSize.H < StageSize.floorG; trop⟩

variable (r : Rolling z.M)
abbrev cuts := (r.trial d.b).toPlates
abbrev axis : GridAction (d.cuts r).toSheets := r.grid d.b z.lit.grid d.grid

variable {r}

omit [Rooted z.M] in
lemma lower_radix : RadixSync z.lit.grid z.lit.W d.b.L := z.extend_radix d.lower
omit [Rooted z.M] in
lemma upper_radix : RadixSync z.lit.grid z.lit.W d.b.U := z.extend_radix d.upper

/-- Low rendering request with our menu of emissions. -/
def file (h : r.Sound) : Ask (d.cuts r) d.scope where
  grid := d.axis r
  pages := r.pages d.b
  total := r.total d.b
  W := z.lit.W
  mod := by change StageSize.floorG.Mod StageSize.rolls; trop
  top := d.b.U
  bounded := h.bounded d.grid d.lower_radix d.upper_radix
  pos := d.mint.pos
  discount := z.discount
  strict := by change StageSize.floorG < EjS 17; trop
  thin := by change Oracle.Thin (EjS 17).v; trop [cloud_thin]
  low := low_slack (by decide)
  compiler := z.pairing .mid
  room := z.room
  S := d.t.N
  menu := d.menu
  legal_menu := d.legal_menu
  range _ := ⟨d.low _,d.high _⟩

/-- Good cuts in rebased system. -/
lemma good_menu (h : r.Sound) (i) : GoodCut (d.cuts r) (d.axis r) (d.menu i) :=
  h.cuts d.grid (z.extend_radix (d.sync i)) (d.low _) (d.high _)

/-- Price guarantee of rebasing. -/
lemma meshSale (h : r.Sound) : MeshSale (d.cuts r) z.sheet :=
  h.price z.ready.watered d.mint

end Hit
end Roost
end OAI.NumberTheory.EllipticRank.Desk
