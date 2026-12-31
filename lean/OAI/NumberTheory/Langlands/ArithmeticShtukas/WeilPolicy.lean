module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AuthenticPolicy.FullPolicy
public import OAI.NumberTheory.Langlands.DonorLaws
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RelativePolicy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative.Stair

/-! Existence of permitted subtotal chains by the staircase construction. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [FirstCountableTopology K]
  [Evaluators K] [DonorLaws K] [HasPicard K] [Hushed K]

theorem exists_authentic : ∃ _ : LevelPolicy K, AuthenticPolicy g K := by
  obtain ⟨a⟩ := Relative.exists_stair g K
  let : LevelPolicy K := {
    group := a.permitted
    normal _ := inferInstance
    closed _ := a.permitted_closed
    good _ := a.permitted_good
    antitone := a.permitted_anti
  }
  refine ⟨inferInstance, ⟨?_, ?_⟩⟩
  · constructor
    intro q
    rw [LieQuotient.ker_proj]
    exact a.permitted_cofinal q
  · intro S s
    refine ⟨a.level S, a.split S, fun x => ?_⟩
    change x ∈ a.permitted S ↔ _
    rw [a.value s, Subgroup.mem_inf, Relative.mem_kernel]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
