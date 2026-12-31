module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe

/-!
# Forest regularity theorem statement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-- Forest regularity by detection and propagation. -/
class RegularityTheorem : Prop where
  loom {R P S B : Type} [Ring R]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
    [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
    {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S} :
    F.Loupe → F.Aligned t → F.Passes t a → F.Loom t a

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
