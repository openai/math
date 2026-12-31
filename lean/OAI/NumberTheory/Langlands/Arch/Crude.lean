module

public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.Arch.Decay
public import OAI.NumberTheory.Langlands.RS.Integral

/-!
# Crude Whittaker decay (interface)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

/-- Decay for every Whittaker coefficient. -/
def WhDecay (b : ℝ) (π : HilbRep (MGL n K)) : Prop :=
  ∀ ψ : AddCharacter K, ψ ≠ 1 → ∀ W ∈ Whittaker ψ π, Decay b W

/-- Decay results common to arbitrary representations. -/
class CrudeWh : Prop where
  decay {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      (π : HilbRep (MGL n K)) :
    ∃ b, 0 ≤ b ∧ WhDecay b π
  unitary {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      (π : HilbRep (MGL n K)) (h : π.Unitary) :
    WhDecay n π
  continuous {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      {π : HilbRep (MGL n K)} {ψ : AddCharacter K} {W} (h : W ∈ Whittaker ψ π) :
    Continuous W
  tilde {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      {b : ℝ} {W : MGL n K → ℂ} (h : Decay b W) :
    Decay b (RS.tilde W)

end OAI.NumberTheory.Langlands.Arch
