module

public import OAI.NumberTheory.Langlands.BlochKato.World
public import OAI.NumberTheory.Langlands.BlochKato.World.Data.ShadowLaw
public import OAI.NumberTheory.Langlands.BlochKato.World.Valid
public import OAI.NumberTheory.Langlands.BaseDual

/-!
# Interface: spectral spines and shadow bound in an arithmetic world
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mark

class BoothTheory : Prop where
  booth {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
      {s : Stock E.R} {W : World C k B E r s}
      [HaveMarker] [B.Valid] [E.Valid]
      {S : Roll K} {T : Surface (C.G k)} (hv : W.Valid S) (hr : B.Dual E r)
      (eq : T.score = C.score S k)
      (good : T.good = C.good) (phi : T.phi = C.phi k)
      (closed : T.opened = ∅) (fin : C.goodᶜ.Finite)
      (hs : (C.score S k).Sound) :
      ∃ b : W.Booth T, b.ShadowLaw

namespace Valid

export BoothTheory (booth)

end Valid

end OAI.NumberTheory.Langlands.BlochKato.World
