module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window

/-!
# The booth window comparison property
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

attribute [local instance] World.good

variable {W} {T : Surface (C.G k)}

/-- The window at any prime, depth interval [0,H], is dominated by
the fresh square on any vertical packet wider than H, via the
shadow relation (D5). -/
def Data.ShadowLaw (d : W.Data T) : Prop :=
  ∀ (p : Nat.Primes) (P : Pack) {H : ℝ}, 0 ≤ H → H < P.size →
    ∀ (A : Cut W.mega.space), (W.stage.gauge 0).Flat A → Apart A P.wire →
    Spines.Shadow.Bounds W.stage P A (W.mega.window (W.spec p) 0 H)
      (fun h => d.ambient.solid p h P.chart)
      (fun h => W.mega.floor (W.spec p) 0 H h A)

end OAI.NumberTheory.Langlands.BlochKato.World
