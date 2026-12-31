module

public import OAI.NumberTheory.Langlands.BlochKato.World.Basic
public import OAI.NumberTheory.Langlands.BlochKato.Projector.Valid.ProjectorValid
public import OAI.NumberTheory.Langlands.Profile.Pull

/-! # Active profile alignment in a World -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

/-- The world realizes the RF/FF comparison. -/
structure Aligned : Prop where
  projector : W.P.Valid
  active : W.mega.Active W.stage W.rfSlot
  agree (n : ℕ) (f : Profile (C.A k)) :
    W.ffSlot n f = W.rfSlot n (f.pull (C.label k))

theorem Aligned.active_ff {W : World C k B E r s} (h : W.Aligned)
    (p : Pack) (f : Profile (C.A k)) :
    W.mega.putCut p.wire.place (W.ffSlot p.level f) =
      W.stage.slot p (.single 0 (f.pull (C.label k))) := by
  rw [h.agree]
  exact h.active ..

end OAI.NumberTheory.Langlands.BlochKato.World
