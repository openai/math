module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LitReady
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Lift

/-- Second ambient realized in W. -/
def Bay.Receives (B : Bay) (W : Coh) [W.Zonal] : Prop :=
  ∃ R : Receiver W B.cost, R.InTune B.δ

class Stitch : Prop where
  stitch {ι : Type} (U : Ultrafilter ι) [FreeUl U] (D₀ : ℕ → ℕ)
    (W : ι → Coh) [∀ i, (W i).Coords] (hw : ∀ i, LitReady D₀ (W i)) :
    ∃ V : Coh, ∃ _ : V.Coords, LitReady D₀ V ∧
      ∀ B : ι → Bay, (∀ i, (B i).Receives (W i)) → Nonempty (Relay U B V)

end OAI.NumberTheory.BSD.RADCOM.C04.FA
