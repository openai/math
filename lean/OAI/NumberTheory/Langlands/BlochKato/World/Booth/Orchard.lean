module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Journey
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PastureAPI

/-!
# Working hypothesis after journey growth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}] [BasicAPI]

abbrev grove (b : W.Booth T) (i : Bool) (p : T.Bad) :=
  b.grow i p (b.Visits i p)

structure Orchard (b : W.Booth T) (h : Heat W.Ext) : Prop where
  lit : b.Lit h
  kit : (b.kit h).Valid
  pasture (i p) : b.Pasture i p (b.grove i p)
  spring (i p) : Pasture.Spring b i p (b.grove i p) h

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
