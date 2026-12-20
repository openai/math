module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Launched
public import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open C05 Energy

variable {R : ℕ} (O : Orchard (launchDims R))

/-- The lane forms in either block are permutation slopes, with the very
same permutation. -/
def PermSlope (π : O.Lane → Equiv.Perm (Fin R)) : Prop :=
  ∀ a i x y,
    (Form.sq (launchDims R) i (Sum.elim x y)).dot (O.g a) =
      PermCharge.slope (π a) x y

def Seeded (C : Sheet) [C.Length] [C.Complete] (K γ : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ π, O.PermSlope π ∧ O.Launched C π K γ n τ

end OAI.NumberTheory.BSD.RADCOM.Orchard
