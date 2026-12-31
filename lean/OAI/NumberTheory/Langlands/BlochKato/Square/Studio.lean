module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Gates
public import OAI.NumberTheory.Langlands.BlochKato.Square.Gated
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
public import OAI.NumberTheory.Langlands.BlochKato.Section.SquareSweep
public import OAI.NumberTheory.Langlands.BlochKato.Corner
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.Form

/-!
# Square studio outputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open Mark

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}
variable {ι : Type} {B : Surface G}

/-- Compatibility with marker gates. -/
structure Viewer.Compatible {A : Slots G ι S} {F : Fam B.D} [Scene F] [Gates F] [Gated S]
    (V : Viewer A F) : Prop where
  ext (c : Circuit) (u : (S.pred Mat.one)ᵒᵈ) : V.ext.inc (c • u) = c • V.ext.inc u
  eval (c : Circuit) (P x) :
    V.eval P (c • x) = (V.eval P x).map (Gated.gate c)
  slot (c : Circuit) (i X) : c • V.slot i X = V.slot i X

/-- Output of the square family constructor. `wire` is the choice of
unary divisor per effective axis constraint grounded in the packet system. -/
structure Studio [Gated S]
    (A : Slots G ι S) (wire : B.Axis → A.Divisor) (F : Fam B.D) [Scene F] [Gates F] where
  valid : F.Valid
  loc : F.Localized
  swept : F.Swept
  corners : Corners F
  lift_ren (g : Sym) : corners.Lifts (F.ren g)
  lift_gate (c : Circuit) : corners.Lifts (F.gate c)
  viewer : Viewer A F
  fits : viewer.Fits wire
  compatible : viewer.Compatible
  pure : viewer.Pure

end OAI.NumberTheory.Langlands.BlochKato.Square
