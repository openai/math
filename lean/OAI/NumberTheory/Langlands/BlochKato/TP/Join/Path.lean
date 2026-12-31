module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Cached
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.United
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.RawGrid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView
public import OAI.ArithmeticGeometry.Langlands.Script.ULScalar

/-!
# Joint actor theorem interface
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open ArithmeticGeometry.Langlands

open TP.Script ArithmeticGeometry.Langlands.Script

def Peeled {D : Ac.{0}} [Abel D] [Tensor D]
    {P α : Type} [SemilatticeSup P] [Nonempty P] [DecidableEq α]
    (g : Grid D P) (Y : Grid D (α → P)) : Prop :=
  ∀ (i : α) (p : α → P),
    ∃ Z : D, Nonempty (g.View Y (Function.update p i) (tRight Z))

/-- Given raw finite tests and the actor grid Y whose axes are formed by tensor spectators
on the sounded unary grid, one may obtain markers and joint actors. -/
def PathAPI [Serre.Available.{0}] : Prop :=
  ∀ {P α : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Finite α] [DecidableEq α] (b : Piers P)
    (R : LAND.Region), R.Closed →
  ∀ {I : Type} (U : UFrame I) (C : I → StageCat),
    (∀ i, R (C i).cat) → (∀ i, AllLengths (C i).cat) →
  ∀ (y : ∀ i, Raw (C i).cat P)
    (snd : Raw.Sound U b.size y),
    Cached U.f b y →
  ∀ (Y : Grid (StageCat.rank U C).cat (α → P)),
    Y.Meet → (∀ p, len _ (Y.obj p) = Yvol b p) →
    Peeled snd.grid Y →
    United R b Y

end OAI.NumberTheory.Langlands.BlochKato.TP.Join
