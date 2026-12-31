module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Law
public import OAI.NumberTheory.Langlands.BlochKato.World.Withdraw
public import OAI.NumberTheory.Langlands.BlochKato.Cash

/-!
# Withdrawal from widthwise settlement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)

open Filter Topology

def weave (l : Stitches (C.G n) W.Ext) : Motif (C.G n) (Cut W.mega.space) :=
  l.motif (Square.atomUp W.fresh.emb) false

def ticket (q p : Pack) (l : Stitches (C.G n) W.Ext) : ℝ :=
  (W.stage.slots.box p.chart q.chart).size ((W.weave l).tri W.stage.slots p.chart q.chart)

def Settled : Prop :=
  ∀ ⦃l : Stitches (C.G n) W.Ext⦄, l.Valid →
    ∀ᶠ q in Pack.outward,
      Tendsto (fun p => W.ticket q p l - p.size * l.mean.H)
        Pack.outward (𝓝 (W.slip l q))

namespace Booth

variable {W} [Square.Gated W.fresh.space]
  {T : Surface (C.G n)} (H : W.Booth T)

open Fam.Model

def Takes : Prop :=
  ∀ ⦃l l' : Stitches (C.G n) W.Ext⦄, l.Valid → l'.Valid →
    ∀ᶠ q in Pack.outward, ∀ᶠ p in Pack.outward,
      cash (H.exhibit l) (H.exhibit l') (wp false q.size p.size) =
        W.ticket q p l' - W.ticket q p l

theorem withdraws_of_takes (hw : W.Settled) (h : H.Takes) : H.Withdraws := by
  intro l l' g
  let : H.F.Sound := ⟨H.studio.valid⟩
  refine iterated_cash g.finite g.finite' g.charges false Pack.size_outward Pack.size_outward ?_
  filter_upwards [hw g.valid,hw g.valid',h g.valid g.valid'] with q hl hl' hg
  refine (hl'.sub hl).congr' (hg.mono fun p hp => ?_)
  dsimp only
  rw [hp,g.mean]
  ring

end Booth
end OAI.NumberTheory.Langlands.BlochKato.World
