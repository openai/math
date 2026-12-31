module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Edge discrepancy on slots associated to rectangular sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

variable {D R : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {cuts : Set D} {a b fee v : D} {J : Type} [Fintype J]

/-- Restrict two rectangular inputs to the edge, then move and compare. -/
def discrepancy (moves : J → F.Op F cuts fee)
    (ha : a ≤ v) (hb : b + fee ≤ v) (s : F.W a) (t : J → F.W b) : F.slot cuts v :=
  (F.up cuts ha).f (F.castZ cuts a s).val -
    ∑ j, ((moves j).map hb).f (F.castZ cuts b (t j)).val

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
