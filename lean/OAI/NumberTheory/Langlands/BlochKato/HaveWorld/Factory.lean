module

public import OAI.NumberTheory.Langlands.BlochKato.World.Valid
public import OAI.NumberTheory.Langlands.Roll.Records
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GoodWire
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.BaseDual

/-!
# Existence of worlds

The stock (in emitter orientation) including marker registers is input
data. This lets different world builds share the stock. Nothing else in a
world needs to be canonical.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open GaloisReciprocity

open ArithmeticIntersections Packet FundamentalCurve

class HaveWorld : Prop where
  valid [HaveStabilizers] {B E : Base} [B.Valid] [E.Valid] {T : Tower B} [T.Valid]
    {r : Arith.Reversal B.R E.R} (hr : B.Dual E r) {s : Stock E.R}
    {S : Roll T.K} {C : Reel T.K} {O : Origins T.K}
    (hS : S.Records) (hC : C.Realizes O) (k : ℕ)
    (hs : ∀ n, Winding.GoodWire E (C.F k)
      ⟨s.spindle.X (levelWidth n), s.spindle.slot (levelWidth n) (C.F k)⟩ (levelWidth n)) :
    ∃ W : World C k B E r s, W.Valid S

end OAI.NumberTheory.Langlands.BlochKato
