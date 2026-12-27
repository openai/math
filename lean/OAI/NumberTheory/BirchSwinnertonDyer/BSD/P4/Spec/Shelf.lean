module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Calibration

/-!
# Archive and stock

The archive on any Basin. Also compatibility with a stock.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open Common P3 P3.Spec
open BSDSpec Laurent SAC Ports

variable (B : Basin)

abbrev archive : Archive (machine B) where
  K := sky B
  Ω := sandstone B.toContext
  recd S _ :=
    { s := scene S
      i := inventory B S _ (scene_opens S)
      c := fun I live => book B I live S
      e := entry B S }

def Hosts (A : Stock weights) : Prop :=
  Solution A ∧ (sky B).Compatible A ∧ Result A

/-- On every Basin, with any compatible stock. -/
def Applies (w : Ports.Word) : Prop :=
  ∀ (B : Basin) (A : Stock weights), Hosts B A →
    w (machine B) (archive B) A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
