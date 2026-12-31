module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshLag
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reel

/-!
The itinerary timing works: lag powers and width fresh
at their respective epochs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


lemma fresh_turns (g : Config F) : Lags.Fresh waitLag (turns g) :=
  Lags.fresh_left _ (l := fun _ n j => ((Fin.val j + 1) * n : ℕ))
    (fun _ => Lags.ray Fin.val Fin.val_injective)

lemma width_far (c : Multiplier) : (Draw.after rounds).Far (width c) :=
  Eventually.of_forall (Draw.tendsto _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
