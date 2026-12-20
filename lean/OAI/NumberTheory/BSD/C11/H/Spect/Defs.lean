module

public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Rect
open HeckeWeil.AR

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

/-- Invariance of interval calls on adjoining a whole spectator factor
on the right. Use over a grid `R.Grid D E F`, where the spectator degree
`E` vanishes (on its regular domain).

Under relative upper semicontinuity, this implies an analogous equality
when adjoining a regular spectator *interval*; see `Spect.corner`.
-/
def Spect (R : Rect L M P) (D : Degree L) (F : Degree P) : Prop :=
  ∀ {a x}, D.reg a → D.reg x → a ≤ x → ∀ t,
    F.callBetween (R.left a) (R.left x) t = D.callBetween a x t * total M

end OAI.NumberTheory.BSD.Rect
