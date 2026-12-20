module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Seed

/-!
# Stages building a valid first system
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

class SlotStage : Prop where
  slots (T : First) [T.Seed] : T.Slots
  localData (T : First) [T.Seed] [T.Slots] : T.Local

class LowerStage : Prop where
  lower (T : First) [T.Seed] [T.Slots]
      {d : Dim T.M} {B : Box} {w : ℝ}
      (p : Nat.Primes) (hp : Unram T.K p)
      (hw : 2 * B.h * lg p < w)
      {x : T.L d w}
      (hhom : ∀ I ≤ B.band,
        I.ell / B.ell * len x ≤ len (x ⊓ T.slots d w (B.withBand I)))
      (y : T.L d w) :
    ENNReal.ofReal ((w - 2 * B.h * lg p) * B.avgNu * len x) ≤
      (T.arith d w).eht y + ENNReal.ofReal (2 * w * B.nuHi * dist x y)

class DrawingStage : Prop where
  drawing (T : First) [T.Seed] [T.Slots] : T.Drawing

/-- May use lower stage for the lower price bound. -/
class CanvasStage : Prop where
  canvas (T : First) [T.Seed] [T.Slots] [T.Drawing] : T.Canvas
  price (T : First) [T.Seed] [T.Slots] [T.Drawing]
    {C : ℝ} (hc : 0 < C) (hf : T.FiberPrice C) : T.Price C

class DigitStage : Prop where
  digit (T : First) [T.Seed] [T.Slots] [T.Drawing] : T.Radices

theorem seed_thm [SlotStage] [DrawingStage] [CanvasStage] [DigitStage] :
    SeedThm where
  valid T _ :=
    have := SlotStage.slots T
    have := DrawingStage.drawing T
    { CanvasStage.canvas T, SlotStage.localData T, DigitStage.digit T with
      toSlots := inferInstance
      toAct := inferInstance }
  price T _ _ hc hf :=
    have := SlotStage.slots T
    have := DrawingStage.drawing T
    CanvasStage.price T hc hf

end OAI.NumberTheory.BSD.RADCOM.First
