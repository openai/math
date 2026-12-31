module

public import OAI.NumberTheory.Langlands.Principal
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerTransfer

/-!
# Whittaker uniqueness for principal series (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

/-- Whittaker functionals on any principal series form one line. -/
class PrincipalWh : Prop where
  unique {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      (χ : Fin n → LocalChar K) : WhUnique (principal χ)
  ne_bot {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      (χ : Fin n → LocalChar K) {ψ : AddCharacter K} (h : ψ ≠ 1) :
        wh ψ (principal χ) ≠ ⊥

end OAI.NumberTheory.Langlands.Arch
