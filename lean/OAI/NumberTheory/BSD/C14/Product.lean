module

public import OAI.NumberTheory.BSD.C13.Turn
public import OAI.NumberTheory.BSD.C14.Row
public import OAI.NumberTheory.BSD.C14.Separate.Label
public import OAI.NumberTheory.BSD.C14.Signed.Key
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

/-!
# Product sectors

One axis, `d` centers, common width A.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Row
open ShaFiniteness
open scoped HeckeWeil.AR.DualLen

variable {X : Case} {S : ArithSys} {u : Param} (r : Row X u) (F : Mixed.Bank X S)

/-- Horizontal product. -/
abbrev Z : S.A.Bundle := F.turn r.dir r.z r.b u.wid

/-- The given blocks are sectors for the joint horizontal grid. -/
def Tabbed (b : Blocks (r.Z F).DCut (Key u)) : Prop :=
  ∀ σ i, b.block σ ≤ F.tab r.dir r.z r.b u.wid i
    (u.asDyad (σ i)) ((u.wid : ℝ) / Fintype.card u.Γ)

end OAI.NumberTheory.BSD.C14.Row
