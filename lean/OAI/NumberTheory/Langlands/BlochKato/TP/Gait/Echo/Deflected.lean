module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-!
# Echo detector: the cycle test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

variable {D R : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {cuts : Set D} {g w v : D}

/-- The discrepancy cochain is the sum of two cycles: a "global" one at `g`, and a
"far-side" one at `w`. This will detect vanishing of a lien-coboundary discrepancy on
the fourth corner of an appropriate square. Applied in fogs. -/
def Deflected (hg : g ≤ v) (hw : w ≤ v) (z : F.slot cuts v) : Prop :=
  ∃ a ∈ (F.slot cuts g).cycles 0, ∃ b ∈ (F.slot cuts w).cycles 0,
    (F.up cuts hg).f a + (F.up cuts hw).f b = z

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
