module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack.Outward
public import OAI.NumberTheory.Langlands.BlochKato.Slim
public import OAI.NumberTheory.Langlands.BlochKato.StitchModel
public import OAI.NumberTheory.Langlands.BlochKato.Section.Sections
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth
import OAI.NumberTheory.Langlands.BlochKato.World.Bare

/-!
# Withdrawal comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)

lemma standardExt : External.Standard W.Ext :=
  ⟨by simp,W.bare.one,W.bare.supported⟩

def slip (l : Stitches (C.G n) W.Ext) (p : Pack) : ℝ :=
  p.size * (W.stage.gauge 0 (l.slim W.fresh.emb false W.stage 0 p)).toReal

namespace Booth

open _root_.Filter Topology

variable {W} [Square.Gated W.fresh.space]
  {T : Surface (C.G n)} (H : W.Booth T)

def exhibit (l : Stitches (C.G n) W.Ext) : H.F.Model :=
  l.model H.viewer.ext W.standardExt

structure Knit (l l' : Stitches (C.G n) W.Ext) : Prop where
  valid : l.Valid
  valid' : l'.Valid
  mean : l.mean = l'.mean
  finite : (H.exhibit l).FiniteChi
  finite' : (H.exhibit l').FiniteChi
  charges : (H.exhibit l).charges = (H.exhibit l').charges

def payout (l l' : Stitches (C.G n) W.Ext) : ℝ :=
  (H.exhibit l).chi.toReal - (H.exhibit l').chi.toReal

def Withdraws : Prop :=
  ∀ ⦃l l'⦄, H.Knit l l' →
    Tendsto (fun p => W.slip l' p - W.slip l p) Pack.outward (𝓝 (H.payout l l'))

end Booth
end OAI.NumberTheory.Langlands.BlochKato.World
