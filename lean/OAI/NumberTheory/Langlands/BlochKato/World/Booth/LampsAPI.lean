module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Kit
public import OAI.NumberTheory.Langlands.BlochKato.World.BoothTheory
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid

/-!
# Validity of kits coming from shadow-law booths

No wind sensors needed for this part of the descent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)} [Fam.BasicAPI]

/-- Setup also used in conjunction with winds and packet convolution. -/
structure Lit (b : W.Booth T) (h : Heat W.Ext) : Prop where
  good : T.good = C.good
  opened : T.opened = ∅
  score : T.score.Valid
  shadow : b.ShadowLaw
  heat : h.Law
class LampsAPI : Prop where
  valid {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
      {s : Stock E.R} {W : World C k B E r s} [HaveMarker] [E.Valid]
      {T : Surface (C.G k)} [Fam.BasicAPI]
      {b : W.Booth T} {h : Heat W.Ext} (l : b.Lit h) :
    (b.kit h).Valid

theorem Lit.valid [E.Valid] [LampsAPI] {b : W.Booth T} {h : Heat W.Ext}
    (l : b.Lit h) : (b.kit h).Valid := LampsAPI.valid l

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
