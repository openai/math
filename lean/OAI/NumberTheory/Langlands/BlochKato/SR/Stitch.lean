module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Thread
public import OAI.NumberTheory.Langlands.BlochKato.Hydrated

/-!
# Stitching endpoint vouchers into layers

Interface for an adapter step in SR.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

def Screen.Wet {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K} (T : Screen B S) : Prop :=
  ∀ o i, (T.view o i).Hydrated

/-- With hydration available in both orientations, the thread has
the layer capability needed in campaigns. -/
def Stitch : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} (Y : Sky T),
    T.Wet → Y.Ready → Y.Thread → Y.Woven Device.Ripe

end OAI.NumberTheory.Langlands.BlochKato.SR
