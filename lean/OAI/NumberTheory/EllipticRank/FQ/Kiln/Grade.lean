module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Reset

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Inv.Palette.Trade

namespace Batch
variable {x : Batch (prod a b)}

@[internal] def rebate (x : Batch (prod a b)) : Oracle.Read :=
  ★[F := z.f](fun w => (F.reader.table w).rebate F.s.B x)

@[internal] def bothWallet (x : Batch (prod a b)) : Oracle.Read :=
  x.low.batch.wallet + x.high.batch.wallet

@[internal] def payoutRead (x : Batch (prod a b)) :=
  (1 - z.d) • x.bothWallet + x.rebate

open Pick

private theorem split_sell {F : Frame} {a b : Shape F.g} {x : Bundle F.C.tokens (a.prod b)}
    (w : Oracle.World) {g : F.toPalette.GoodFork (fork F x)} {earn : Bool}
    (h : Honest (F.reader.table w) (F.reader.fee w) (.split _ g earn)) :
    let cost := (k F x).batch.l.total (F.reader.fee w) + (i F x).batch.l.total (F.reader.fee w)
    (if earn then (1-F.s.disc)*cost + (F.reader.table w).rebate F.s.B x else cost) ≤
      x.l.total (F.reader.fee w) + F.s.slack (a.prod b).vol := by
  simp only [Honest,input,output] at h
  have v : Inv.Palette.Trade.vol (.split _ g earn) = (a.prod b).vol := by
    change (fork F x).src.total _ = _
    rw [total]; exact x.vol.symm
  simp only [total,v,slot_simp] at h
  dsimp only
  rw [Coin.total,Coin.total,Pick.rebate _ _ (F.reader.blanket w).toInvariant]
  cases earn
  · simpa [payout,payoff] using! h
  · exact h

theorem on_both (h : x.Ready) :
    On z fun w => x.bothWallet w ≤ x.wallet w + slack (prod a b) := by
  unfold On
  std_named [g := h.goodPick]
  exact ⟨.trade (.split _ g false),trivial,fun _ => split_sell _ (g:=g) (earn:=false)⟩

theorem on_rebate (h : x.Ready) :
    On z fun w => x.payoutRead w ≤ x.wallet w + slack (prod a b) := by
  unfold On
  std_named [g := h.goodPick]
  exact ⟨.trade (.split _ g true),trivial,fun _ => split_sell _ (g:=g) (earn:=true)⟩

variable {y : Batch a}

theorem chart_reads (h : y.Ready) (f : z.sig.Arr a b) :
    Reads z Oracle.master (y.chart f).bothWallet
      (ht ((y.zone h).ker f) + ht ((y.zone h).image f)) := by
  rw [← zone_sortK, ← zone_sortI]
  exact (ht_reads ..).add (ht_reads ..)

/-- Height pays for kernel and image. -/
theorem chart_grade (h : y.Ready) (f : z.sig.Arr a b) :
    ht ((y.zone h).ker f) + ht ((y.zone h).image f) ≤ ht (y.zone h) := by
  have on := on_both (h.chart f)
  rw [wallet_chart] at on
  exact reads_slack (chart_reads ..) (ht_reads y h) on _ (fun _ u => u)

/-- Also pay rebate if charging `1+disc` times height. -/
theorem chart_bonus (h : y.Ready) (f : z.sig.Arr a b) {r}
    (hr : Reads z Oracle.master (y.chart f).rebate r) :
    ht ((y.zone h).ker f) + ht ((y.zone h).image f) + r ≤ (1+disc z) * ht (y.zone h) := by
  have on := on_rebate (h.chart f)
  rw [wallet_chart] at on
  have pay := reads_slack (((chart_reads h f).mul (show z.G.Mod (1-z.d) by trop)).add hr)
    (ht_reads y h) on _ (fun _ u => u)
  rw [show z.G.res (1-z.d) = 1-disc z from by
    unfold disc; rw [Scale.res_sub z.G.mod_one (by trop),Scale.res_one]] at pay
  linarith [mul_le_mul_of_nonneg_left (chart_grade h f) disc_nonneg]

end Batch

theorem ht_weight : HX.IsWeight (@ht z) where
  isLegal := legal_ht
  nonneg U := Batch.amount_nn _ (emblem_ready U)
  grade U f := by obtain ⟨x,h,rfl⟩ := rep U; exact Batch.chart_grade h f
  prod_le _ _ := (ht_prod ..).le
