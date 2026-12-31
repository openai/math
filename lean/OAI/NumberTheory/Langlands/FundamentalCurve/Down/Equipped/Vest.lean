module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Compass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Pitch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LoftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Weft

/-! Gear predicate used to proceed after passing to a fixed loft word,
with transverse marker geometry. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var
open scoped Ac

variable [Division] [TorsionData] [Code.Phases]
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
variable {X : C} {M : ModeAlg} {w : Tree}
variable {G : Ac.{0}} [Abel G] [Measured G]
variable {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}

/-- The cloth equipped, relative to an ambient pigment, compass and yaw. -/
structure Equipped (F : Cloth S A)
    (s : Studio M X) (p : Pigment C) (c : Compass X) (y : Yaw X)
    {g : AF G C} (i : Lens g (A 0) (w.eval X)) : Prop
    extends S.Illustration (F.m 0) s i, S.Runway (F.m 0) where
  weft : Weft F
  ink : ∃ k : Pigment G, S.Tints k ∧ Sketches (gallery k) A ∧
    ∀ a Z, g.map (k a Z) = p a (g Z)
  pitch : Pitch y (A.post g) i.i
  beacon : Beacon (A.post g) i.i.hom (c.amp w)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
