module

public import OAI.NumberTheory.Langlands.BlochKato.Take
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Bare
import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Withdrawal via pricing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)


open Filter Square

lemma requests_weave {l : Stitches (C.G n) W.Ext} (hl : l.Valid)
    {u} (hu : Local u) (hb : l.Based u) : (W.weave l).Requests W.stage 0 u where
  fits := hl.fits _ _
  partition := l.motif_partition _ _
  local_ := hu
  based := hb.motif _ _
  clear i j := by
    let x := OrderDual.ofDual ((l.pin i).frame.other j)
    change (W.stage.gauge 0).cut (Cut.place (.single 0) (W.fresh.emb x)) = 0
    rw [RawPP.Height.cut_place]
    exact (W.fresh_mem _).mp (W.fresh.emb_mem x)

lemma fee_weave (l : Stitches (C.G n) W.Ext) (q : Pack) :
    (W.weave l).fee W.stage 0 q.chart ⊥ = W.slip l q := by
  rw [weave, Motif.fee, sup_bot_eq, l.slot_slim, RawPP.Height.cut_copies,
    Pack.card_keys, ENNReal.toReal_mul, ENNReal.toReal_natCast, slip]
  rfl

variable {W} [W.stage.slots.DivisorAlgebra]

lemma settled (h : Motif.Law W.stage 0) : W.Settled := by
  intro l hl
  obtain ⟨_,hu,hb⟩ := l.exists_based W.standardExt
  have hm : (W.weave l).mean = l.mean := l.motif_mean _ false
  simpa only [ticket,hm, W.fee_weave] using h.bare (W.requests_weave hl hu hb)

lemma Booth.withdraws [Gated W.fresh.space]
    {T : Surface (C.G n)} (H : W.Booth T)
    (h : Motif.Law W.stage 0) : H.Withdraws :=
  H.withdraws_of_takes (settled h) H.takes

end OAI.NumberTheory.Langlands.BlochKato.World
